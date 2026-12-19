# Four paths at even-square orders

Let the order be $4q^2$ with $q\ge4$, and suppose four vertex-disjoint paths cover the graph. Measure each path by its number of vertices. Lean verifies Yu’s deadline of $4q$ rounds for delays at most four whenever the three shortest paths have lengths other than $(1,2,2)$, $(2,2,2)$, or $(2,2,4)$. These three patterns still require a graph argument. [Yu, Question 5.2](https://arxiv.org/pdf/2612.24508v1#page=10) · [Earlier four-path result](https://github.com/lean4human/L4H-20261218-183348-2579-WeightedGraphBurningWithMaximumDelayFour/pull/3#issuecomment-7868856293)

Each odd width $1,3,\ldots,2q-1$ occurs four times. Their sum is exactly $4q^2$. In the reduction from order $4(q+1)^2$, remove the four largest windows while preserving each path length clipped at five. With at least one window left to remove, some path can absorb a whole window while keeping its clipped length. Otherwise the four paths could have at most $20+8q$ vertices between them, below the required total. This reduces the packing to order 64, where Lean checks 2,277 explicit assignments after sorting the path sizes.

The three exceptional patterns require at least five unit windows. Length one requires one unit window, length two requires two, and length four requires at least one. The arithmetic has exactly four unit windows. Lean verifies this obstruction for exact allocations and separately translates the successful allocations into legal calendars with the frozen activation rules.

## Replay

Run from the repository root with the pinned Lean 4.35.0 and Mathlib environment set up. The three shared calendar files come from the fixed predecessor on the original pull request.

```sh
mathlib_path=$(cd lean/environment && lake env printenv LEAN_PATH) || exit
build_dir=$(mktemp -d) || exit
cp lean/targets/proposition/Target.lean research/delay-four-even-squares/*.lean "$build_dir/"
pr_repo=chronoai-kai/L4H-20261218-183348-2579-WeightedGraphBurningWithMaximumDelayFour
pr_head=992b86e917a2044994336358d51a03a91018ced0
for name in Legalization WalkCapacity WalkCalendar; do
  curl -fsSL "https://raw.githubusercontent.com/$pr_repo/$pr_head/research/delay-four-covering-walks/$name.lean" -o "$build_dir/$name.lean" || exit
done
cd "$build_dir" || exit
export LEAN_PATH="$PWD:$mathlib_path"
for name in Target Legalization WalkCapacity WalkCalendar EvenSquareAllocation Order64Witnesses Order64Check EvenSquareCalendar; do
  lean +leanprover/lean4:v4.35.0 --trust=0 -DwarningAsError=true -DmaxRecDepth=8192 -o "$name.olean" "$name.lean" || exit
done
```

The witness generator can regenerate `Order64Witnesses.lean`. Lean checks the witnesses independently. Codex developed and verified the new argument. The previous source calendar and legalization work is credited in the original pull request. Original additions are licensed under CC BY 4.0. [License](https://creativecommons.org/licenses/by/4.0/)
