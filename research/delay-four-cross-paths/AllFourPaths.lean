import LastProfileApplication
import EvenSquareCalendar
import FourPaths
import Order64Graph

open scoped BigOperators
namespace DelayFour
open YuWeightedBurning

/-- The four-path bound at every even-square order of at least 64. -/
theorem connected_even_square_four_paths {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : V → ℕ} (connected : G.Connected) (delays : ∀ v, w v ≤ 4)
    {q : ℕ} (large : 4 ≤ q) (order : Fintype.card V = 4 * q ^ 2)
    {a b : Fin 4 → V} (path : ∀ side, G.Walk (a side) (b side))
    (simple : ∀ side, (path side).IsPath)
    (disjoint : ∀ i j, i ≠ j → ∀ v, v ∈ (path i).support → v ∉ (path j).support)
    (covers : ∀ v, ∃ side, v ∈ (path side).support) :
    ∃ S : Calendar V, Legal G w S ∧
      Completes G w S ⌈Real.sqrt ((Fintype.card V : ℝ) * 4)⌉₊ := by
  classical
  let sizes (i : Fin 4) := (path i).length + 1
  by_cases allowed : allowedProfile (clipped sizes)
  · exact even_square_four_paths delays (by omega) order path simple disjoint covers allowed
  unfold allowedProfile at allowed
  push Not at allowed
  obtain ⟨π, _, exceptional⟩ := allowed
  have smallEq (i : Fin 4) (m : ℕ) (hm : m < 5) (e : clipped sizes (π i) = m) :
      (path (π i)).length + 1 = m := by
    change min ((path (π i)).length + 1) 5 = m at e
    omega
  have realOrder : (Fintype.card V : ℝ) * 4 = ((4 * q : ℕ) : ℝ) ^ 2 := by
    norm_cast
    rw [order]
    ring
  rw [realOrder, Real.sqrt_sq (by positivity), Nat.ceil_natCast]
  have useShort (small : ∀ i : Fin 3, (path (π i.castSucc)).length ≤ 1) :
      ∃ S : Calendar V, Legal G w S ∧ Completes G w S (4 * q) := by
    refine connected_even_square_with_short_paths connected delays (by omega) order
      (path (π 3)) (simple _) (fun i : Fin 3 => path (π i.castSucc))
      (fun i => simple _) small ?_ ?_
    · intro i
      apply disjoint
      intro eq
      have bad := congrArg Fin.val (π.injective eq)
      have hi := i.isLt
      change 3 = i.val at bad
      omega
    · intro v
      obtain ⟨j, hj⟩ := covers v
      have moved : v ∈ (path (π (π.symm j))).support := by rw [π.apply_symm_apply]; exact hj
      generalize π.symm j = t at moved
      fin_cases t
      · exact Or.inr ⟨0,moved⟩
      · exact Or.inr ⟨1,moved⟩
      · exact Or.inr ⟨2,moved⟩
      · exact Or.inl moved
  rcases exceptional with ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂ | h₂⟩
  · have j₀ := smallEq 0 1 (by decide) h₀
    have j₁ := smallEq 1 2 (by decide) h₁
    have j₂ := smallEq 2 2 (by decide) h₂
    apply useShort
    intro i
    fin_cases i
    · change (path (π 0)).length ≤ 1; omega
    · change (path (π 1)).length ≤ 1; omega
    · change (path (π 2)).length ≤ 1; omega
  · have j₀ := smallEq 0 2 (by decide) h₀
    have j₁ := smallEq 1 2 (by decide) h₁
    have j₂ := smallEq 2 2 (by decide) h₂
    apply useShort
    intro i
    fin_cases i
    · change (path (π 0)).length ≤ 1; omega
    · change (path (π 1)).length ≤ 1; omega
    · change (path (π 2)).length ≤ 1; omega
  · have j₀ := smallEq 0 2 (by decide) h₀
    have j₁ := smallEq 1 2 (by decide) h₁
    have j₂ := smallEq 2 4 (by decide) h₂
    let reindex : Equiv.Perm (Fin 4) := (finRotate 4).symm.trans π
    let reordered (i : Fin 4) := path (reindex i)
    have cover' (v : V) : ∃ i, v ∈ (reordered i).support := by
      obtain ⟨side, hv⟩ := covers v
      refine ⟨reindex.symm side, ?_⟩
      change v ∈ (path (reindex (reindex.symm side))).support
      rw [reindex.apply_symm_apply]
      exact hv
    have l₁ : (reordered 1).length = 1 := by change (path (π 0)).length = 1; omega
    have l₂ : (reordered 2).length = 1 := by change (path (π 1)).length = 1; omega
    have l₃ : (reordered 3).length = 3 := by change (path (π 2)).length = 3; omega
    by_cases later : 5 ≤ q
    · refine connected_even_square_last_profile connected delays later order reordered
        (fun i => simple _) ?_ cover' l₁ l₂ l₃
      intro i j ne
      exact disjoint _ _ (fun h => ne (reindex.injective h))
    have firstSquare : q = 4 := by omega
    subst q
    have neq : reindex 0 ≠ reindex 1 := by
      exact fun h => (by decide : (0 : Fin 4) ≠ 1) (reindex.injective h)
    have differs : a (reindex 1) ∉ (reordered 0).support :=
      fun h => disjoint _ _ neq _ h ((reordered 1).start_mem_support)
    let supports (i : Fin 4) := (reordered i).support.toFinset
    have pairwise : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint supports := by
      intro i _ j _ ne
      simpa [supports, Finset.disjoint_left] using disjoint (reindex i) (reindex j)
        (fun h => ne (reindex.injective h))
    have whole : (Finset.univ.biUnion supports : Finset V) = Finset.univ := by
      ext v
      obtain ⟨i, h⟩ := cover' v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact ⟨i, by simpa [supports] using h⟩
    have counts := congrArg Finset.card whole
    rw [Finset.card_biUnion pairwise] at counts
    have hlen : (reordered 0).length = 55 := by
      have nodup (i : Fin 4) : (reordered i).support.Nodup :=
        (simple (reindex i)).support_nodup
      have lengths : ∑ i : Fin 4, ((reordered i).length + 1) = 64 := by
        simpa [supports, List.toFinset_card_of_nodup (nodup _), order] using counts
      rw [Fin.sum_univ_four, l₁, l₂, l₃] at lengths
      omega
    exact Order64.order64_last_profile reordered connected delays cover' differs hlen l₁ l₂ l₃

/-- Combining the even-square and non-even-square cases gives a single
bound for every connected four-path cover with at least 64 vertices. -/
theorem connected_four_paths_ge_sixty_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : V → ℕ} (connected : G.Connected) (delays : ∀ v, w v ≤ 4)
    (large : 64 ≤ Fintype.card V)
    {a b : Fin 4 → V} (path : ∀ side, G.Walk (a side) (b side))
    (simple : ∀ side, (path side).IsPath)
    (disjoint : ∀ i j, i ≠ j → ∀ v, v ∈ (path i).support → v ∉ (path j).support)
    (covers : ∀ v, ∃ side, v ∈ (path side).support) :
    ∃ S : Calendar V, Legal G w S ∧
      Completes G w S ⌈Real.sqrt ((Fintype.card V : ℝ) * 4)⌉₊ := by
  by_cases square : ∃ q : ℕ, Fintype.card V = (2 * q)^2
  · obtain ⟨q, hq⟩ := square
    have order : Fintype.card V = 4 * q ^ 2 := by rw [hq]; ring
    have small : 4 ≤ q := by
      by_contra! h
      have := Nat.pow_le_pow_left (show q ≤ 3 by omega) 2
      omega
    exact connected_even_square_four_paths connected delays small order path simple disjoint covers
  · exact ceiling_of_four_disjoint_paths delays (by simpa using square) path simple disjoint covers

end DelayFour

#print axioms DelayFour.connected_four_paths_ge_sixty_four
