from pathlib import Path
import sys

output = Path(sys.argv[1])
packed = {(0, 0, 0, 0): 0}
for index in range(16):
    width = 2 * (index // 4) + 1
    following = {}
    for shape, code in packed.items():
        for side in range(4):
            new_shape = (*shape[:side], shape[side] + width, *shape[side + 1 :])
            following[new_shape] = code + side * 4**index
    packed = following

excluded = {(1, 2, 2), (2, 2, 2), (2, 2, 4)}
rows = []
total = 0
for a in range(17):
    blocks = []
    for b in range(a, (64 - a)//3 + 1):
        certificates = []
        for c in range(b, (64 - a - b)//2 + 1):
            d = 64 - a - b - c
            code = packed.get((a,b,c,d))
            assert (code is None) == ((a,b,c) in excluded)
            total += code is not None
            certificates.append(0 if code is None else code)
        blocks.append("#[" + ", ".join(map(str, certificates)) + "]")
    rows.append("  #[\n    " + ",\n    ".join(blocks) + "\n  ]")
definitions = [
    f"private def row{index} : Array (Array Nat) :=\n{row}\n"
    for index, row in enumerate(rows)
]
output.write_text(
    "\n".join(definitions)
    + "\n/-- Witnesses ordered by the three smallest sizes. Base-four digits specify successive paths. -/\n"
    + "def order64Witnesses : Array (Array (Array Nat)) := #["
    + ", ".join(f"row{index}" for index in range(len(rows)))
    + "]\n"
)
print(f"Verified {total} sorted assignments with explicit witnesses.")
