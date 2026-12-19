import WalkCalendar

namespace YuWeightedBurning

private def fourWalkBudget (k : ℕ) : ℕ :=
  walkCapacity 4 k - if k < 5 then 0 else 1

private theorem fourWalkBudget_increment {k : ℕ} :
    fourWalkBudget (k + 1) ≤ fourWalkBudget k + (2 * (k / 4) + 1) := by
  unfold fourWalkBudget
  rw [walkCapacity_succ]
  split <;> split <;> omega

private theorem fourWalkBudget_large_enough {k needed : ℕ}
    (h : fourWalkBudget k + needed ≤ fourWalkBudget (k + 1)) :
    3 * needed < fourWalkBudget k + 4 := by
  have hwidth := fourWalkBudget_increment (k := k)
  have hle : needed ≤ 2 * (k / 4) + 1 := by omega
  by_cases hsmall : k < 8
  · interval_cases k <;> norm_num [fourWalkBudget, walkCapacity_succ, walkCapacity] at h ⊢ <;> omega
  · let q := k / 4
    have hq : 2 ≤ q := by dsimp [q]; omega
    have hmul : 4 * q ≤ k := by dsimp [q]; omega
    have hcap : 4 * q ^ 2 ≤ walkCapacity 4 k := by
      have hsq := (Nat.pow_le_pow_left hmul 2).trans
        (sq_le_weighted_walkCapacity (by decide : 0 < 4) k)
      rw [show (4 * q) ^ 2 = 4 * (4 * q ^ 2) by ring] at hsq
      exact Nat.le_of_mul_le_mul_left hsq (by decide)
    have hquadratic : 6 * q < 4 * q ^ 2 := by
      have hqprod := Nat.mul_le_mul_left q hq
      nlinarith only [hqprod, hq]
    have heq : fourWalkBudget k = walkCapacity 4 k - 1 := by
      simp [fourWalkBudget, show ¬ k < 5 by omega]
    change needed ≤ 2 * q + 1 at hle
    omega

private theorem centers_for_four_walks (k : ℕ) (sizes : Fin 4 → ℕ)
    (budget : ∑ side, sizes side ≤ fourWalkBudget k) :
    ∃ center : ℕ → Fin 4 × ℕ, ∀ side i, i < sizes side →
      ∃ j < k, (center j).1 = side ∧
        i ≤ (center j).2 + j / 4 ∧ (center j).2 ≤ i + j / 4 := by
  induction k generalizing sizes with
  | zero =>
    have hzero : fourWalkBudget 0 = 0 := rfl
    rw [hzero] at budget
    refine ⟨fun _ => (0, 0), fun side i hi => ?_⟩
    have hside := Finset.single_le_sum (f := sizes) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ side)
    omega
  | succ k ih =>
    classical
    by_cases previous : ∑ side, sizes side ≤ fourWalkBudget k
    · obtain ⟨centers, cover⟩ := ih sizes previous
      refine ⟨centers, fun side i hi => ?_⟩
      obtain ⟨j, hj, hcover⟩ := cover side i hi
      exact ⟨j, by omega, hcover⟩
    let needed := (∑ side, sizes side) - fourWalkBudget k
    have hpos : 0 < needed := Nat.sub_pos_of_lt (Nat.lt_of_not_ge previous)
    have hsum : fourWalkBudget k + needed = ∑ side, sizes side := by
      dsimp only [needed]
      omega
    have hnew : fourWalkBudget k + needed ≤ fourWalkBudget (k + 1) := hsum ▸ budget
    have hwidth : needed ≤ 2 * (k / 4) + 1 := by
      have := fourWalkBudget_increment (k := k)
      omega
    have hfit : ∃ side, needed ≤ sizes side := by
      by_contra! hsmall
      have hcap : (∑ side, sizes side) ≤ 4 * (needed - 1) := by
        calc
          _ ≤ (∑ _ : Fin 4, (needed - 1)) := Finset.sum_le_sum (fun side _ =>
            Nat.le_sub_one_of_lt (hsmall side))
          _ = _ := by simp
      have := fourWalkBudget_large_enough hnew
      omega
    obtain ⟨side, hside⟩ := hfit
    let shortened := Function.update sizes side (sizes side - needed)
    have point : ∀ j, sizes j = shortened j + if j = side then needed else 0 := by
      intro j
      by_cases same : j = side
      · subst j
        simpa [shortened] using (Nat.sub_add_cancel hside).symm
      · simp [shortened, same]
    have hshort : (∑ j, shortened j) ≤ fourWalkBudget k := by
      have summed : ∑ j, sizes j = (∑ j, shortened j) + needed := by
        conv_lhs => rw [show sizes = fun j => shortened j + if j = side then needed else 0
          from funext point]
        simp [Finset.sum_add_distrib]
      omega
    obtain ⟨prior, covered⟩ := ih shortened hshort
    let center (j : ℕ) := if j = k then (side, shortened side + k / 4) else prior j
    refine ⟨center, fun part i hi => ?_⟩
    by_cases old : i < shortened part
    · obtain ⟨j, hj, hside, low, high⟩ := covered part i old
      exact ⟨j, by omega, by simpa [center, Nat.ne_of_lt hj] using ⟨hside, low, high⟩⟩
    · have equal : part = side := by
        by_contra ne
        exact old (by simpa [shortened, ne] using hi)
      subst part
      have sizesEq : sizes side = shortened side + needed := by simpa using point side
      rw [sizesEq] at hi
      refine ⟨k, by omega, ?_⟩
      simp only [center, ite_true, true_and]
      omega

/-- Four indexed walks can use full capacity through four rounds and all but
one position thereafter. -/
theorem legal_calendar_of_four_walks {V : Type*} {G : SimpleGraph V} {w : V → ℕ}
    {k : ℕ} (walk : Fin 4 → ℕ → V)
    (steps : ∀ side i, walk side i = walk side (i + 1) ∨ G.Adj (walk side i) (walk side (i + 1)))
    (delays : ∀ v, w v ≤ 4) (sizes : Fin 4 → ℕ)
    (covers : ∀ v, ∃ side i, i < sizes side ∧ walk side i = v)
    (budget : ∑ side, sizes side ≤ walkCapacity 4 k - if k < 5 then 0 else 1) :
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S k := by
  obtain ⟨center, covered⟩ := centers_for_four_walks k sizes budget
  let S : Calendar V := fun t =>
    let pt := center (k - 1 - t)
    if t < k then some (walk pt.1 pt.2) else none
  apply (completes_iff_legal_completes G w k).mp
  refine ⟨S, fun v => ?_⟩
  obtain ⟨side, i, hi, rfl⟩ := covers v
  obtain ⟨j, hj, sameSide, lower, upper⟩ := covered side i hi
  refine reach_of_center (steps side) delays hj ?_ lower upper
  have flip : k - 1 - (k - 1 - j) = j := by omega
  have inTime : k - 1 - j < k := by omega
  simp [S, flip, inTime, sameSide]

/-- Four disjoint paths give the square-root deadline whenever the graph order
is not the square of an even integer. -/
theorem ceiling_of_four_disjoint_paths {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : V → ℕ} (delays : ∀ v, w v ≤ 4)
    (not_even_square : ∀ q : ℕ, Fintype.card V ≠ (2 * q)^2)
    {a b : Fin 4 → V} (path : ∀ side, G.Walk (a side) (b side))
    (simple : ∀ side, (path side).IsPath)
    (disjoint : ∀ i j, i ≠ j → ∀ v, v ∈ (path i).support → v ∉ (path j).support)
    (covers : ∀ v, ∃ side, v ∈ (path side).support) :
    ∃ S : Calendar V, Legal G w S ∧
      Completes G w S ⌈Real.sqrt ((Fintype.card V : ℝ) * 4)⌉₊ := by
  classical
  let n := Fintype.card V
  let k := ⌈Real.sqrt ((n : ℝ) * 4)⌉₊
  have sqrtLe : Real.sqrt ((n : ℝ) * 4) ≤ k := Nat.le_ceil _
  have square := Real.sq_sqrt (show 0 ≤ (n : ℝ) * 4 by positivity)
  have nLe : n * 4 ≤ k ^ 2 := by
    exact_mod_cast (show (n : ℝ) * 4 ≤ (k : ℝ) ^ 2 by
      nlinarith [Real.sqrt_nonneg ((n : ℝ) * 4)])
  have capacity : n < walkCapacity 4 k := by
    have hident := walkCapacity_identity (by decide : 0 < 4) k
    have hrem : k % 4 < 4 := Nat.mod_lt k (by decide)
    by_cases hzero : k % 4 = 0
    · have hdecomp : k = 4 * (k / 4) := by omega
      have hstrict : n * 4 < k ^ 2 := by
        apply lt_of_le_of_ne nLe
        intro heq
        apply not_even_square (k / 4)
        rw [hdecomp] at heq
        have hp : (4 * (k / 4)) ^ 2 = 4 * (2 * (k / 4)) ^ 2 := by ring
        omega
      simp only [hzero, zero_pow (by decide : 2 ≠ 0), add_zero, mul_zero] at hident
      omega
    · interval_cases h : k % 4 <;> simp_all <;> omega
  let supports (i : Fin 4) := (path i).support.toFinset
  have pairwise : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint supports := by
    intro i _ j _ ne
    simpa [supports, Finset.disjoint_left] using disjoint i j ne
  have lengths : ∑ i, ((path i).length + 1) ≤ n := by
    have total := Finset.card_le_univ (Finset.univ.biUnion supports)
    rw [Finset.card_biUnion pairwise] at total
    simpa [n, supports, List.toFinset_card_of_nodup (simple _).support_nodup] using total
  change ∃ S : Calendar V, Legal G w S ∧ Completes G w S k
  refine legal_calendar_of_four_walks (fun side => (path side).getVert) ?_ delays
    (fun side => (path side).length + 1) ?_ (lengths.trans (by split <;> omega))
  · intro side i
    by_cases hi : i < (path side).length
    · exact Or.inr ((path side).adj_getVert_succ hi)
    · exact Or.inl (((path side).getVert_of_length_le (i := i) (by omega)).trans
        ((path side).getVert_of_length_le (i := i + 1) (by omega)).symm)
  · intro v
    obtain ⟨side, present⟩ := covers v
    refine ⟨side, (path side).support.idxOf v, ?_, (path side).getVert_support_idxOf present⟩
    simpa only [SimpleGraph.Walk.length_support] using List.idxOf_lt_length_iff.mpr present

/-- At five rounds the sizes 2, 2, 2, 1 have total capacity seven, but
the single radius-one window cannot be assigned without wasting a position. -/
theorem four_walk_capacity_obstruction : ¬ ∃ assign : Fin 5 → Fin 4,
    ∀ side : Fin 4, (![2, 2, 2, 1] : Fin 4 → ℕ) side ≤
      ∑ round : Fin 5, (if assign round = side then 2 * (round.val / 4) + 1 else 0) := by
  decide +kernel

end YuWeightedBurning

#print axioms YuWeightedBurning.legal_calendar_of_four_walks
#print axioms YuWeightedBurning.ceiling_of_four_disjoint_paths
#print axioms YuWeightedBurning.four_walk_capacity_obstruction
