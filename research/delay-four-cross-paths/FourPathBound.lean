import SmallPathVerify
import AllFourPaths

open scoped BigOperators
namespace DelayFour

open YuWeightedBurning

private theorem small_even_square_with_four_paths {V : Type*} [Fintype V]
    {G : SimpleGraph V} {w : V → Nat} (connected : G.Connected)
    (delays : ∀ v, w v ≤ 4) {q : Nat} (hq : q = 2 ∨ q = 3)
    (order : Fintype.card V = 4 * q ^ 2)
    {a b : Fin 4 → V} (path : ∀ i, G.Walk (a i) (b i))
    (simple : ∀ i, (path i).IsPath)
    (disjoint : ∀ i j, i ≠ j → ∀ v ∈ (path i).support, v ∉ (path j).support)
    (covers : ∀ v, ∃ i, v ∈ (path i).support) :
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S (4*q) := by
  classical
  let sizes (i : Fin 4) := (path i).length + 1
  let sets (i : Fin 4) := (path i).support.toFinset
  have pairwise : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint sets := by
    intro i _ j _ ne
    simpa [sets, Finset.disjoint_left] using disjoint i j ne
  have every : (Finset.univ.biUnion sets : Finset V) = Finset.univ := by
    ext v
    obtain ⟨i, h⟩ := covers v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨i, by simpa [sets] using h⟩
  have total : ∑ i, sizes i = 4 * q ^ 2 := by
    have count := congrArg Finset.card every
    rw [Finset.card_biUnion pairwise] at count
    simpa [sizes, sets, List.toFinset_card_of_nodup (simple _).support_nodup, order] using count
  let π := Tuple.sort sizes
  have sorted : Monotone (sizes ∘ π) := Tuple.monotone_sort sizes
  have total' : ∑ i, (sizes ∘ π) i = 4 * q ^ 2 := (Equiv.sum_comp π sizes).trans total
  rcases SmallOrders.pack_or_exception q hq (sizes ∘ π) (fun _ => Nat.succ_pos _) sorted total' with
    packed | ⟨p, code, shape⟩
  · have unsorted : Packed (4*q) sizes := by
      simpa [Function.comp_def] using packed.reindex π.symm
    refine legal_of_packing (fun i => (path i).getVert) (fun i => walk_steps (path i))
      delays sizes ?_ unsorted
    intro v
    obtain ⟨i, hi⟩ := covers v
    obtain ⟨k, hk, ek⟩ := walk_index (path i) hi
    exact ⟨i,k,hk,ek⟩
  · rw [← code]
    refine SmallOrders.calendar_of_exception delays p (fun i => path (π i))
      (fun i => congrFun shape i) connected ?_ ?_
    · intro inMain
      have ne : π 0 ≠ π 1 := fun h => (by decide : (0 : Fin 4) ≠ 1) (π.injective h)
      exact disjoint _ _ ne _ inMain ((path (π 1)).start_mem_support)
    · intro v
      obtain ⟨i,hi⟩ := covers v
      refine ⟨π.symm i, ?_⟩
      rw [π.apply_symm_apply]
      exact hi

private theorem four_vertices_burn_in_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : V → Nat} (order : Fintype.card V = 4) :
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S 4 := by
  classical
  let e : V ≃ Fin 4 := Fintype.equivFinOfCardEq order
  let calendar : Calendar V := fun t => if ht : t < 4 then some (e.symm ⟨t, ht⟩) else none
  apply (completes_iff_legal_completes G w 4).mp
  refine ⟨calendar, fun v => ?_⟩
  have h : (e v).val < 4 := (e v).isLt
  exact .source (t := (e v).val) (by simp [calendar, h]) (by omega)

/-- Yu's deadline holds at every order for connected graphs covered by four
vertex-disjoint paths. -/
theorem connected_four_path_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : V → Nat} (connected : G.Connected) (delays : ∀ v, w v ≤ 4)
    {a b : Fin 4 → V} (path : ∀ i, G.Walk (a i) (b i))
    (simple : ∀ i, (path i).IsPath)
    (disjoint : ∀ i j, i ≠ j → ∀ v ∈ (path i).support, v ∉ (path j).support)
    (covers : ∀ v, ∃ i, v ∈ (path i).support) :
    ∃ S : Calendar V, Legal G w S ∧
      Completes G w S ⌈Real.sqrt ((Fintype.card V : ℝ) * 4)⌉₊ := by
  by_cases large : 64 ≤ Fintype.card V
  · exact connected_four_paths_ge_sixty_four connected delays large path simple disjoint covers
  by_cases square : ∃ q : Nat, Fintype.card V = (2 * q)^2
  · obtain ⟨q, hq⟩ := square
    have order : Fintype.card V = 4 * q ^ 2 := by rw [hq]; ring
    have pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨a 0⟩
    have small : q ≤ 3 := by
      by_contra! h
      have := Nat.pow_le_pow_left (show 4 ≤ q by omega) 2
      omega
    have nonzero : 0 < q := by
      by_contra! h
      have zero : q = 0 := by omega
      simp [zero] at order
      omega
    have root : (Fintype.card V : ℝ) * 4 = ((4 * q : Nat) : ℝ) ^ 2 := by
      norm_cast
      rw [order]
      ring
    rw [root, Real.sqrt_sq (by positivity), Nat.ceil_natCast]
    by_cases one : q = 1
    · subst q
      exact four_vertices_burn_in_four (by simpa using order)
    · exact small_even_square_with_four_paths connected delays (by omega) order path simple disjoint covers
  · exact ceiling_of_four_disjoint_paths delays (by simpa using square) path simple disjoint covers

end DelayFour

#print axioms DelayFour.connected_four_path_bound
