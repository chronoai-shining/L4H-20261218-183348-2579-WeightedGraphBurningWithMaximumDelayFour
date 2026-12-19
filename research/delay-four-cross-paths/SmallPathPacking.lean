import SmallPathData
import EvenSquareCalendar

open scoped BigOperators
namespace DelayFour
namespace SmallOrders

def codegree (p : Fin 11) : Nat := (smallExceptionalProfiles[p.val]!).1

def pathSizes (p : Fin 11) : Fin 4 → Nat :=
  let row := (smallExceptionalProfiles[p.val]!).2
  ![row.1, row.2.1, row.2.2.1, row.2.2.2]

private def assigned (code k : Nat) : Fin 4 :=
  ⟨code / 4 ^ k % 4, Nat.mod_lt _ (by decide)⟩

private def produced (code : Nat) : Nat → Fin 4 → Nat
  | 0 => fun _ => 0
  | k + 1 => fun i => produced code k i +
    if i = assigned code k then 2 * (k / 4) + 1 else 0

private theorem packed_produced (code k : Nat) : Packed k (produced code k) := by
  induction k with
  | zero => exact Packed.zero
  | succ k ih => exact Packed.step ih (assigned code k)

private def packCode (q a b c : Nat) : Nat :=
  let table := if q = 2 then smallPack16 else smallPack36
  ((table[a]!)[b - a]!)[c - b]!

private def sufficient (q a b c : Nat) : Prop :=
  let d := 4*q*q - a - b - c
  let sizes := produced (packCode q a b c) (4*q)
  0 < a → a ≤ b → b ≤ c → c ≤ d →
    (sizes 0 = a ∧ sizes 1 = b ∧ sizes 2 = c ∧ sizes 3 = d) ∨
      (∃ p : Fin 11, codegree p = q ∧ pathSizes p 0 = a ∧ pathSizes p 1 = b ∧
        pathSizes p 2 = c ∧ pathSizes p 3 = d)

private instance (q a b c : Nat) : Decidable (sufficient q a b c) := by
  unfold sufficient
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem pack_checked (q : Nat) (hq : q = 2 ∨ q = 3) (a : Fin 10) :
    ∀ b : Fin 13, ∀ c : Fin 19, sufficient q a.val b.val c.val := by
  rcases hq with rfl | rfl <;> fin_cases a <;> decide +kernel

theorem pack_or_exception (q : Nat) (hq : q = 2 ∨ q = 3)
    (sizes : Fin 4 → Nat) (positive : ∀ i, 0 < sizes i) (sorted : Monotone sizes)
    (total : ∑ i, sizes i = 4 * q ^ 2) :
    Packed (4*q) sizes ∨ (∃ p : Fin 11, codegree p = q ∧ pathSizes p = sizes) := by
  have ab := sorted (show (0 : Fin 4) ≤ 1 by decide)
  have bc := sorted (show (1 : Fin 4) ≤ 2 by decide)
  have cd := sorted (show (2 : Fin 4) ≤ 3 by decide)
  have bound : 4*q^2 ≤ 36 := by rcases hq with rfl | rfl <;> decide
  rw [Fin.sum_univ_four] at total
  let a : Fin 10 := ⟨sizes 0, by omega⟩
  let b : Fin 13 := ⟨sizes 1, by omega⟩
  let c : Fin 19 := ⟨sizes 2, by omega⟩
  have hlast : sizes 3 = 4*q*q - a.val - b.val - c.val := by
    have h : 4*q*q = 4*q^2 := by ring
    dsimp [a,b,c]
    omega
  rcases pack_checked q hq a b c (positive 0) ab bc (hlast ▸ cd) with
    ⟨h₀, h₁, h₂, h₃⟩ | ⟨p, pq, h₀,h₁,h₂,h₃⟩
  · left
    have eq : sizes = produced (packCode q a.val b.val c.val) (4*q) := by
      funext i
      fin_cases i
      · exact h₀.symm
      · exact h₁.symm
      · exact h₂.symm
      · exact hlast.trans h₃.symm
    rw [eq]
    exact packed_produced _ _
  · right
    refine ⟨p,pq,?_⟩
    funext i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃.trans hlast.symm

end SmallOrders
end DelayFour

#print axioms DelayFour.SmallOrders.pack_or_exception
