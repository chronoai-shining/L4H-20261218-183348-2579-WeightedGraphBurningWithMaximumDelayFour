import Order64Check
import WalkCalendar

open scoped BigOperators

namespace DelayFour

theorem Packed.centers {k : ℕ} {sizes : Fin 4 → ℕ} (packing : Packed k sizes) :
    ∃ center : ℕ → Fin 4 × ℕ, ∀ side i, i < sizes side →
      ∃ j < k, (center j).1 = side ∧
        i ≤ (center j).2 + j / 4 ∧ (center j).2 ≤ i + j / 4 := by
  induction packing with
  | zero =>
    exact ⟨fun _ => (0, 0), fun _ i hi => (Nat.not_lt_zero i hi).elim⟩
  | @step k sizes packing side ih =>
    obtain ⟨prior, covered⟩ := ih
    let center (j : ℕ) := if j = k then (side, sizes side + k / 4) else prior j
    refine ⟨center, fun part i hi => ?_⟩
    by_cases old : i < sizes part
    · obtain ⟨j, hj, hside, low, high⟩ := covered part i old
      exact ⟨j, by omega, by simpa [center, Nat.ne_of_lt hj] using ⟨hside, low, high⟩⟩
    · have equal : part = side := by
        by_contra ne
        simp [ne, old] at hi
      subst part
      simp only [ite_true] at hi
      refine ⟨k, by omega, ?_⟩
      simp only [center, ite_true, true_and]
      omega

open YuWeightedBurning

theorem legal_of_packing {V : Type*} {G : SimpleGraph V} {w : V → ℕ}
    {k : ℕ} (walk : Fin 4 → ℕ → V)
    (steps : ∀ side i, walk side i = walk side (i + 1) ∨ G.Adj (walk side i) (walk side (i + 1)))
    (delays : ∀ v, w v ≤ 4) (sizes : Fin 4 → ℕ)
    (covers : ∀ v, ∃ side i, i < sizes side ∧ walk side i = v)
    (packing : Packed k sizes) :
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S k := by
  obtain ⟨center, covered⟩ := packing.centers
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

/-- At every even-square order at least 64, four disjoint covering paths
give Yu's deadline outside three specified patterns for the three shorter paths. -/
theorem even_square_four_paths {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : V → ℕ} (delays : ∀ v, w v ≤ 4)
    {q : ℕ} (large : 4 ≤ q) (order : Fintype.card V = 4 * q ^ 2)
    {a b : Fin 4 → V} (path : ∀ side, G.Walk (a side) (b side))
    (simple : ∀ side, (path side).IsPath)
    (disjoint : ∀ i j, i ≠ j → ∀ v, v ∈ (path i).support → v ∉ (path j).support)
    (covers : ∀ v, ∃ side, v ∈ (path side).support)
    (profile : allowedProfile (clipped (fun side => (path side).length + 1))) :
    ∃ S : Calendar V, Legal G w S ∧
      Completes G w S ⌈Real.sqrt ((Fintype.card V : ℝ) * 4)⌉₊ := by
  classical
  let supports (i : Fin 4) := (path i).support.toFinset
  have pairwise : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint supports := by
    intro i _ j _ ne
    simpa [supports, Finset.disjoint_left] using disjoint i j ne
  have union_eq : (Finset.univ.biUnion supports : Finset V) = Finset.univ := by
    ext v
    obtain ⟨side, h⟩ := covers v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨side, by simpa [supports] using h⟩
  have lengths : ∑ i, ((path i).length + 1) = 4 * q ^ 2 := by
    have total := congrArg Finset.card union_eq
    rw [Finset.card_biUnion pairwise] at total
    simpa [supports, List.toFinset_card_of_nodup (simple _).support_nodup, order] using total
  have realOrder : (Fintype.card V : ℝ) * 4 = ((4 * q : ℕ) : ℝ) ^ 2 := by
    norm_cast
    rw [order]
    ring
  rw [realOrder, Real.sqrt_sq (by positivity), Nat.ceil_natCast]
  refine legal_of_packing (fun side => (path side).getVert) ?_ delays
    (fun side => (path side).length + 1) ?_
    (pack_from_allowed_profile q large _ profile lengths)
  · intro side i
    by_cases hi : i < (path side).length
    · exact Or.inr ((path side).adj_getVert_succ hi)
    · exact Or.inl (((path side).getVert_of_length_le (i := i) (by omega)).trans
        ((path side).getVert_of_length_le (i := i + 1) (by omega)).symm)
  · intro v
    obtain ⟨side, present⟩ := covers v
    refine ⟨side, (path side).support.idxOf v, ?_, (path side).getVert_support_idxOf present⟩
    simpa only [SimpleGraph.Walk.length_support] using List.idxOf_lt_length_iff.mpr present

end DelayFour

#print axioms DelayFour.even_square_four_paths
