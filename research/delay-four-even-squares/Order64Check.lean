import EvenSquareAllocation
import Order64Witnesses
import Mathlib.Data.Fin.Tuple.Sort

open scoped BigOperators
namespace DelayFour

def excluded (a b c : ℕ) : Prop :=
  (a = 1 ∧ b = 2 ∧ c = 2) ∨ (a = 2 ∧ b = 2 ∧ (c = 2 ∨ c = 4))

instance (a b c : ℕ) : Decidable (excluded a b c) := by unfold excluded; infer_instance

private def assignment (certificate k : ℕ) : Fin 4 :=
  ⟨certificate / 4 ^ k % 4, Nat.mod_lt _ (by decide)⟩

private def produced (certificate : ℕ) : ℕ → Fin 4 → ℕ
  | 0 => fun _ => 0
  | k + 1 => fun i => produced certificate k i +
      if i = assignment certificate k then 2 * (k / 4) + 1 else 0

private theorem packed_produced (certificate k : ℕ) : Packed k (produced certificate k) := by
  induction k with
  | zero => exact Packed.zero
  | succ k ih => exact Packed.step ih (assignment certificate k)

private def witness (a b c : ℕ) :=
  ((order64Witnesses[a]!)[b - a]!)[c - b]!

private def good (a b c : ℕ) : Prop :=
  a ≤ b → b ≤ c → c ≤ 64 - a - b - c → ¬ excluded a b c →
    let sizes := produced (witness a b c) 16
    sizes 0 = a ∧ sizes 1 = b ∧ sizes 2 = c ∧ sizes 3 = 64 - a - b - c

private instance (a b c : ℕ) : Decidable (good a b c) := by unfold good; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem certificates_checked (a : Fin 17) :
    ∀ b : Fin 22, ∀ c : Fin 33, good a.val b.val c.val := by
  fin_cases a <;> decide +kernel

theorem Packed.reindex {k : ℕ} {sizes : Fin 4 → ℕ}
    (h : Packed k sizes) (π : Equiv.Perm (Fin 4)) : Packed k (sizes ∘ π) := by
  induction h with
  | zero => exact Packed.zero
  | @step k sizes p side ih =>
    have moved := ih.step (π.symm side)
    convert moved using 1
    funext i
    simp [Equiv.eq_symm_apply]

theorem pack_order_sixty_four (sizes : Fin 4 → ℕ) (sorted : Monotone sizes)
    (total : ∑ i, sizes i = 64)
    (allowed : ¬ excluded (sizes 0) (sizes 1) (sizes 2)) : Packed 16 sizes := by
  have ab := sorted (show (0 : Fin 4) ≤ 1 by decide)
  have bc := sorted (show (1 : Fin 4) ≤ 2 by decide)
  have cd := sorted (show (2 : Fin 4) ≤ 3 by decide)
  rw [Fin.sum_univ_four] at total
  let a : Fin 17 := ⟨sizes 0, by omega⟩
  let b : Fin 22 := ⟨sizes 1, by omega⟩
  let c : Fin 33 := ⟨sizes 2, by omega⟩
  have hlast : sizes 3 = 64 - a.val - b.val - c.val := by
    dsimp [a, b, c]
    omega
  obtain ⟨h₀, h₁, h₂, h₃⟩ :=
    certificates_checked a b c ab bc (hlast ▸ cd) allowed
  have eq : sizes = produced (witness a.val b.val c.val) 16 := by
    funext i
    fin_cases i
    · exact h₀.symm
    · exact h₁.symm
    · exact h₂.symm
    · exact hlast.trans h₃.symm
  exact eq ▸ packed_produced _ _

/-- A size profile is allowed whenever its three smallest sizes do not make
one of the three exceptional triples. Clipping at five retains this property. -/
def allowedProfile (profile : Fin 4 → ℕ) : Prop :=
  ∀ π : Equiv.Perm (Fin 4), Monotone (profile ∘ π) →
    ¬ excluded (profile (π 0)) (profile (π 1)) (profile (π 2))

theorem pack_from_allowed_profile (q : ℕ) (large : 4 ≤ q) (sizes : Fin 4 → ℕ)
    (h : allowedProfile (clipped sizes)) (total : ∑ i, sizes i = 4 * q ^ 2) :
    Packed (4 * q) sizes := by
  apply lift_from_order_sixty_four (clipped sizes) (fun i => min_le_right _ _) _ q large sizes rfl total
  intro base p baseTotal
  let π := Tuple.sort base
  have sorted : Monotone (base ∘ π) := Tuple.monotone_sort base
  have sortedClip : Monotone (clipped sizes ∘ π) := by
    rw [← p]
    intro i j le
    exact min_le_min (sorted le) le_rfl
  have allowed := h π sortedClip
  have baseAllowed : ¬ excluded ((base ∘ π) 0) ((base ∘ π) 1) ((base ∘ π) 2) := by
    intro e
    apply allowed
    rw [← p]
    rcases e with e | e
    · have ⟨h₀, h₁, h₂⟩ := e
      simp [excluded, clipped] at h₀ h₁ h₂ ⊢
      omega
    · have ⟨h₀, h₁, h₂⟩ := e
      simp [excluded, clipped] at h₀ h₁ h₂ ⊢
      omega
  have sortedTotal : ∑ i, (base ∘ π) i = 64 := (Equiv.sum_comp π base).trans baseTotal
  have pack := (pack_order_sixty_four (base ∘ π) sorted sortedTotal baseAllowed).reindex π.symm
  simpa [Function.comp_def] using pack

/-- The three exceptional triples of lengths cannot fit into any exact allocation. -/
theorem excluded_not_packed {k : ℕ} {sizes : Fin 4 → ℕ}
    (h : excluded (sizes 0) (sizes 1) (sizes 2)) : ¬ Packed k sizes := by
  intro pack
  have bound := pack.unit_bound
  rw [Fin.sum_univ_four] at bound
  rcases h with ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂ | h₂⟩ <;>
    norm_num [h₀, h₁, h₂, requiredUnitWindows] at bound <;> omega

end DelayFour

#print axioms DelayFour.pack_from_allowed_profile
#print axioms DelayFour.excluded_not_packed
