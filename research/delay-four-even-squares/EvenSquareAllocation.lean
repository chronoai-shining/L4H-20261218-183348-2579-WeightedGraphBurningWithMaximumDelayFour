import Mathlib.Tactic

open scoped BigOperators

namespace DelayFour

/-- The first k windows, in increasing radius order, split into four prescribed lengths. -/
inductive Packed : ℕ → (Fin 4 → ℕ) → Prop
  | zero : Packed 0 (fun _ => 0)
  | step {k : ℕ} {sizes : Fin 4 → ℕ}
      (previous : Packed k sizes) (side : Fin 4) :
      Packed (k + 1) (fun i => sizes i + if i = side then 2 * (k / 4) + 1 else 0)

def clipped (sizes : Fin 4 → ℕ) : Fin 4 → ℕ := fun i => min (sizes i) 5

private theorem extend_after_square {q : ℕ} (large : 4 ≤ q)
    (profile : Fin 4 → ℕ) (bounded : ∀ i, profile i ≤ 5)
    (base : ∀ sizes : Fin 4 → ℕ, clipped sizes = profile →
      ∑ i, sizes i = 4 * q ^ 2 → Packed (4 * q) sizes)
    (t : ℕ) (small : t ≤ 4) (sizes : Fin 4 → ℕ)
    (preserved : clipped sizes = profile)
    (total : ∑ i, sizes i = 4 * q ^ 2 + t * (2 * q + 1)) :
    Packed (4 * q + t) sizes := by
  induction t generalizing sizes with
  | zero =>
    apply base sizes preserved
    simpa using total
  | succ t ih =>
    classical
    let width := 2 * q + 1
    have fixed (i : Fin 4) : min (sizes i) 5 = profile i := congrFun preserved i
    have enough : ∃ side, profile side + width ≤ sizes side := by
      by_contra! noneEnough
      have sumBound : ∑ i, sizes i ≤ ∑ i, (profile i + (width - 1)) :=
        Finset.sum_le_sum (fun i _ => by have := noneEnough i; omega)
      rw [Finset.sum_add_distrib] at sumBound
      have profileBound : ∑ i, profile i ≤ 20 := by
        calc
          _ ≤ ∑ _ : Fin 4, 5 := Finset.sum_le_sum (fun i _ => bounded i)
          _ = 20 := by decide
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sumBound
      have lower : 16 * q ≤ 4 * q ^ 2 := by nlinarith [Nat.mul_le_mul_right q large]
      have totalLower : 4 * q ^ 2 ≤ ∑ i, sizes i := by rw [total]; omega
      dsimp [width] at sumBound
      omega
    obtain ⟨side, fits⟩ := enough
    let shorter := Function.update sizes side (sizes side - width)
    have shorter_p (i : Fin 4) : min (shorter i) 5 = profile i := by
      by_cases same : i = side
      · subst i
        have hp := fixed side
        have hp5 : profile side = 5 := by
          have : 5 ≤ sizes side := by dsimp [width] at fits; omega
          rw [min_eq_right this] at hp
          exact hp.symm
        have : 5 ≤ sizes side - width := by omega
        simpa [shorter, hp5] using min_eq_right this
      · simpa [shorter, same] using fixed i
    have restored (i : Fin 4) : sizes i = shorter i + if i = side then width else 0 := by
      by_cases same : i = side
      · subst i
        simpa [shorter] using (Nat.sub_add_cancel (show width ≤ sizes side by omega)).symm
      · simp [shorter, same]
    have sumRestored : ∑ i, sizes i = (∑ i, shorter i) + width := by
      conv_lhs => rw [show sizes = _ from funext restored]
      simp [Finset.sum_add_distrib]
    have shorterSum : ∑ i, shorter i = 4 * q ^ 2 + t * width := by
      rw [Nat.succ_mul t (2 * q + 1)] at total
      dsimp [width] at sumRestored ⊢
      omega
    have prev := ih (by omega) shorter (funext shorter_p) shorterSum
    have tier : (4 * q + t) / 4 = q := by omega
    have added := Packed.step prev side
    rw [tier] at added
    exact (show sizes = _ from funext restored) ▸ added

/-- Any collection of clipped profiles that can be packed at order 64 can
be packed at every larger even-square order. -/
theorem lift_from_order_sixty_four (profile : Fin 4 → ℕ) (bounded : ∀ i, profile i ≤ 5)
    (base : ∀ sizes : Fin 4 → ℕ, clipped sizes = profile →
      ∑ i, sizes i = 64 → Packed 16 sizes) :
    ∀ q ≥ 4, ∀ sizes : Fin 4 → ℕ, clipped sizes = profile →
      ∑ i, sizes i = 4 * q ^ 2 → Packed (4 * q) sizes := by
  intro q large
  induction q, large using Nat.le_induction with
  | base => simpa using base
  | succ q large ih =>
    intro sizes preserved total
    have total' : ∑ i, sizes i = 4 * q ^ 2 + 4 * (2 * q + 1) := by rw [total]; ring
    have result := extend_after_square large profile bounded ih 4 le_rfl sizes preserved total'
    simpa only [Nat.mul_succ] using result

/-- Lengths one, two and four force this many unit windows. -/
def requiredUnitWindows (n : ℕ) : ℕ :=
  if n = 1 then 1 else if n = 2 then 2 else if n = 4 then 1 else 0

private theorem requiredUnits_add (n q : ℕ) :
    requiredUnitWindows (n + (2 * q + 1)) ≤
      requiredUnitWindows n + (if q = 0 then 1 else 0) := by
  unfold requiredUnitWindows
  split_ifs <;> omega

theorem Packed.unit_bound {k : ℕ} {sizes : Fin 4 → ℕ} (pack : Packed k sizes) :
    (∑ i, requiredUnitWindows (sizes i)) ≤ min k 4 := by
  induction pack with
  | zero => simp [requiredUnitWindows]
  | @step k sizes packed side ih =>
    have step :
        (∑ i, requiredUnitWindows (sizes i + if i = side then 2 * (k / 4) + 1 else 0)) ≤
          ∑ i, (requiredUnitWindows (sizes i) + if i = side ∧ k < 4 then 1 else 0) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hs : i = side
      · subst i
        simpa [show k / 4 = 0 ↔ k < 4 by omega] using requiredUnits_add (sizes side) (k / 4)
      · simp [hs]
    change (∑ i, requiredUnitWindows (sizes i + if i = side then 2 * (k / 4) + 1 else 0)) ≤ min (k + 1) 4
    rw [Finset.sum_add_distrib] at step
    by_cases short : k < 4
    · simp [short] at step
      omega
    · simp [short] at step
      omega

end DelayFour

#print axioms DelayFour.lift_from_order_sixty_four
#print axioms DelayFour.Packed.unit_bound
