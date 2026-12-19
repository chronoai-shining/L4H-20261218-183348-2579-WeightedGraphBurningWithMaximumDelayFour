import CrossPathCalendar

open scoped BigOperators
namespace DelayFour

open YuWeightedBurning

private theorem reserved_square_capacity {q : ℕ} (large : 5 ≤ q) (reserved : Finset ℕ)
    (small : reserved ⊆ Finset.range 5) :
    let oldest := 4 * q - 1
    (∑ j ∈ availableWindows (· ∉ reserved) oldest, oddWidth j) +
      oddWidth oldest + ∑ j ∈ reserved, oddWidth j = 4 * q ^ 2 := by
  let oldest := 4 * q - 1
  have hOld : oldest + 1 = 4 * q := by dsimp [oldest]; omega
  have cap : walkCapacity 4 (oldest + 1) = 4 * q ^ 2 := by
    rw [hOld]
    have formula := walkCapacity_identity (by decide : 0 < 4) (4 * q)
    have noRem : (4 * q) % 4 = 0 := by omega
    rw [noRem] at formula
    simp only [zero_pow (by decide : 2 ≠ 0), add_zero, mul_zero] at formula
    have eq : (4 * q)^2 = 4 * (4 * q^2) := by ring
    rw [eq] at formula
    omega
  have included : reserved ⊆ Finset.range oldest := by
    intro i hi
    have hs := Finset.mem_range.mp (small hi)
    apply Finset.mem_range.mpr
    dsimp [oldest]
    omega
  have partition := Finset.sum_sdiff (s₁ := reserved) (s₂ := Finset.range oldest) (f := oddWidth) included
  have filterEq :
      availableWindows (· ∉ reserved) oldest = Finset.range oldest \ reserved := by
    ext i
    simp [availableWindows]
  rw [walkCapacity_succ] at cap
  change walkCapacity 4 oldest + oddWidth oldest = _ at cap
  change (∑ j ∈ Finset.range oldest \ reserved, oddWidth j) +
    (∑ j ∈ reserved, oddWidth j) = walkCapacity 4 oldest at partition
  change (∑ j ∈ availableWindows (· ∉ reserved) oldest, oddWidth j) +
    oddWidth oldest + ∑ j ∈ reserved, oddWidth j = 4 * q ^ 2
  rw [filterEq]
  omega

variable {V : Type*} {G : SimpleGraph V} {w : V → ℕ}

abbrev WalkSteps (G : SimpleGraph V) (walk : ℕ → V) : Prop :=
  ∀ i, walk i = walk (i + 1) ∨ G.Adj (walk i) (walk (i + 1))

theorem reaches_walk_at_index {S : Calendar V} {k j a c b d : ℕ}
    {main attached : ℕ → V} (mainSteps : WalkSteps G main) (shortSteps : WalkSteps G attached)
    (link : G.Adj (main a) (attached b)) (delays : ∀ v, w v ≤ 4)
    (round : j < k) (room : d ≤ j / 4) (source : S (k - 1 - j) = some (main c))
    (left : c ≤ a + (j / 4 - d)) (right : a ≤ c + (j / 4 - d))
    (hb : b < d) (i : ℕ) (hi : i < d) :
    ActiveBy G w S k (attached i) := by
  by_cases forward : b ≤ i
  · have step : WalkSteps G (fun t => attached (b + t)) := by
      intro t
      simpa only [Nat.add_assoc] using shortSteps (b + t)
    have link' : G.Adj (main a) (attached (b + 0)) := by simpa using link
    have h := reaches_attached_walk main (fun t => attached (b + t))
      mainSteps step link' delays round room source left right (i - b) (by omega)
    simpa [Nat.add_sub_of_le forward] using h
  · have step : WalkSteps G (fun t => attached (b - t)) := by
      intro t
      by_cases ht : t < b
      · have identity : b - (t + 1) + 1 = b - t := by omega
        rcases shortSteps (b - (t + 1)) with eq | adj
        · exact Or.inl (by rw [identity] at eq; exact eq.symm)
        · exact Or.inr (by rw [identity] at adj; exact adj.symm)
      · exact Or.inl (by simp [show b - t = 0 by omega, show b - (t + 1) = 0 by omega])
    have link' : G.Adj (main a) (attached (b - 0)) := by simpa using link
    have h := reaches_attached_walk main (fun t => attached (b - t))
      mainSteps step link' delays round room source left right (b - i) (by omega)
    simpa [show b - (b - i) = i by omega] using h

/-- Preserve the earliest source for an attachment at any index of the
short path, and retain an arbitrary allocation of the five latest slots. -/
theorem even_square_with_reserved_sources
    {main attached : ℕ → V} (mainSteps : WalkSteps G main) (shortSteps : WalkSteps G attached)
    (delays : ∀ v, w v ≤ 4) {q length a b d : ℕ}
    (large : 5 ≤ q) (ha : a < length) (hb : b < d) (depth : d < q)
    (link : G.Adj (main a) (attached b)) (reserved : Finset ℕ)
    (small : reserved ⊆ Finset.range 5)
    (count : length + d + ∑ j ∈ reserved, oddWidth j = 4 * q ^ 2)
    (retained : ℕ → Option V)
    (otherCovered : ∀ S : Calendar V, (∀ j ∈ reserved, S (4 * q - 1 - j) = retained j) →
      ∀ v, (¬ ∃ i < length, main i = v) → (¬ ∃ i < d, attached i = v) →
        ActiveBy G w S (4 * q) v) :
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S (4 * q) := by
  classical
  let oldest := 4 * q - 1
  have hOld : oldest + 1 = 4 * q := by dsimp [oldest]; omega
  have rad : oldest / 4 = q - 1 := by dsimp [oldest]; omega
  have room : d ≤ oldest / 4 := by omega
  have width : 2 ≤ 2 * (oldest / 4) - d := by omega
  have total := reserved_square_capacity large reserved small
  have balance : length + d =
      (∑ j ∈ availableWindows (· ∉ reserved) oldest, oddWidth j) + oddWidth oldest := by
    change (∑ j ∈ availableWindows (· ∉ reserved) oldest, oddWidth j) +
      oddWidth oldest + ∑ j ∈ reserved, oddWidth j = _ at total
    omega
  have available (j : ℕ) (hj : 5 ≤ j) : j ∉ reserved :=
    fun h => (Nat.not_lt_of_ge hj) (Finset.mem_range.mp (small h))
  obtain ⟨S, preserves, mainActive, c, source, left, right⟩ :=
    calendar_covers_main main mainSteps delays (· ∉ reserved) oldest
      (fun j high _ => available j high) retained ha room width balance
  have given (j : ℕ) (hj : j ∈ reserved) : S (4 * q - 1 - j) = retained j := by
    have bound := Finset.mem_range.mp (small hj)
    exact preserves j (by dsimp [oldest]; omega) (by simpa using hj)
  apply (completes_iff_legal_completes G w (4 * q)).mp
  refine ⟨S, fun v => ?_⟩
  by_cases m : ∃ i < length, main i = v
  · obtain ⟨i, hi, rfl⟩ := m
    rw [← hOld]
    exact mainActive i hi
  by_cases short : ∃ i < d, attached i = v
  · obtain ⟨i, hi, rfl⟩ := short
    rw [← hOld]
    exact reaches_walk_at_index mainSteps shortSteps link delays
      (show oldest < oldest + 1 by omega) room (by simpa using source) left right hb i hi
  exact otherCovered S given v m short

end DelayFour

#print axioms DelayFour.even_square_with_reserved_sources
