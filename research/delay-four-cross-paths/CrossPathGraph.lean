import CrossPathSpecialization

open scoped BigOperators
namespace DelayFour

open YuWeightedBurning
open SimpleGraph

private theorem walk_steps {V : Type*} {G : SimpleGraph V} {u v : V} (walk : G.Walk u v) :
    ∀ i, walk.getVert i = walk.getVert (i + 1) ∨ G.Adj (walk.getVert i) (walk.getVert (i + 1)) := by
  intro i
  by_cases hi : i < walk.length
  · exact Or.inr (walk.adj_getVert_succ hi)
  · exact Or.inl ((walk.getVert_of_length_le (i := i) (by omega)).trans
      ((walk.getVert_of_length_le (i := i + 1) (by omega)).symm))

private theorem walk_index {V : Type*} {G : SimpleGraph V} {u v z : V}
    (walk : G.Walk u v) (present : z ∈ walk.support) :
    ∃ i < walk.length + 1, walk.getVert i = z := by
  obtain ⟨i, eq, le⟩ := Walk.mem_support_iff_exists_getVert.mp present
  exact ⟨i, by omega, eq⟩

theorem even_square_with_endpoint_attachment {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℕ}
    (delays : ∀ v, w v ≤ 4) {q : ℕ} (large : 4 ≤ q) (order : Fintype.card V = 4 * q ^ 2)
    {u v x y : V} (main : G.Walk u v) (attached : G.Walk x y)
    (mpath : main.IsPath) (apath : attached.IsPath)
    (disjoint : ∀ z ∈ main.support, z ∉ attached.support)
    (near : ∃ z ∈ main.support, G.Adj z x) (short : attached.length + 1 < q)
    (remaining : Fintype.card V ≤ (main.length + 1) + (attached.length + 1) + 4) :
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S (4 * q) := by
  classical
  let mainSet := main.support.toFinset
  let attachedSet := attached.support.toFinset
  let both := mainSet ∪ attachedSet
  let rest : Finset V := Finset.univ \ both
  have hs : Disjoint mainSet attachedSet := by
    simpa [mainSet, attachedSet, Finset.disjoint_left] using disjoint
  have sizes : both.card = (main.length + 1) + (attached.length + 1) := by
    simpa [both, mainSet, attachedSet, List.toFinset_card_of_nodup mpath.support_nodup,
      List.toFinset_card_of_nodup apath.support_nodup] using Finset.card_union_of_disjoint hs
  have allSizes : rest.card + both.card = Fintype.card V := by
    simpa only [rest, Finset.card_univ] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ both)
  have reserve : rest.card ≤ 4 := by omega
  have counts : (main.length + 1) + (attached.length + 1) + rest.card = 4 * q ^ 2 := by omega
  obtain ⟨z, present, edge⟩ := near
  obtain ⟨i, hi, eq⟩ := walk_index main present
  let other (j : Fin rest.card) : V := (rest.equivFin.symm j : rest)
  refine even_square_with_attached_walk main.getVert attached.getVert (walk_steps main)
    (walk_steps attached) delays large reserve short hi ?_ counts other ?_
  · simpa [eq] using edge
  · intro z
    by_cases m : z ∈ main.support
    · exact Or.inl (walk_index main m)
    by_cases a : z ∈ attached.support
    · exact Or.inr (Or.inl (walk_index attached a))
    · have present : z ∈ rest := by simp [rest, both, mainSet, attachedSet, m, a]
      exact Or.inr (Or.inr ⟨rest.equivFin ⟨z, present⟩, by simp [other]⟩)

/-- If a connected graph has a long path and its remaining vertices are
covered by paths of at most two vertices, a boundary edge joins the long
path to an endpoint of a short one. -/
theorem connected_even_square_with_short_paths {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℕ}
    (connected : G.Connected) (delays : ∀ v, w v ≤ 4)
    {q : ℕ} (large : 4 ≤ q) (order : Fintype.card V = 4 * q ^ 2)
    {u v : V} (main : G.Walk u v) (mainPath : main.IsPath)
    {a b : Fin 3 → V} (shorts : ∀ i, G.Walk (a i) (b i))
    (paths : ∀ i, (shorts i).IsPath) (small : ∀ i, (shorts i).length ≤ 1)
    (disjoint : ∀ i z, z ∈ main.support → z ∉ (shorts i).support)
    (covers : ∀ z, z ∈ main.support ∨ ∃ i, z ∈ (shorts i).support) :
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S (4 * q) := by
  classical
  let mainSet := main.support.toFinset
  let supports (i : Fin 3) := (shorts i).support.toFinset
  have union_eq : (mainSet ∪ Finset.univ.biUnion supports : Finset V) = Finset.univ := by
    ext z
    simpa [mainSet, supports] using covers z
  have countBound : Fintype.card V ≤ main.length + 1 + ∑ i, ((shorts i).length + 1) := by
    calc
      Fintype.card V = (mainSet ∪ Finset.univ.biUnion supports).card := by simp [union_eq]
      _ ≤ mainSet.card + (Finset.univ.biUnion supports).card := Finset.card_union_le _ _
      _ ≤ mainSet.card + ∑ i, (supports i).card :=
        Nat.add_le_add_left (Finset.card_biUnion_le) _
      _ = _ := by
        simp [mainSet, supports, List.toFinset_card_of_nodup mainPath.support_nodup,
          List.toFinset_card_of_nodup (paths _).support_nodup]
  have remaining (i : Fin 3) : Fintype.card V ≤ main.length + (shorts i).length + 6 := by
    have h₀ := small 0
    have h₁ := small 1
    have h₂ := small 2
    rw [Fin.sum_univ_three] at countBound
    fin_cases i
    · change Fintype.card V ≤ main.length + (shorts 0).length + 6
      omega
    · change Fintype.card V ≤ main.length + (shorts 1).length + 6
      omega
    · change Fintype.card V ≤ main.length + (shorts 2).length + 6
      omega
  have away : a 0 ∉ main.support :=
    fun h => disjoint 0 _ h (shorts 0).start_mem_support
  obtain ⟨walk⟩ := connected.preconnected u (a 0)
  obtain ⟨dart, _, inMain, outside⟩ :=
    walk.exists_boundary_dart ({z | z ∈ main.support} : Set V) main.start_mem_support away
  obtain ⟨i, inShort⟩ := (covers dart.snd).resolve_left outside
  obtain ⟨index, eq, hi⟩ := Walk.mem_support_iff_exists_getVert.mp inShort
  have width := small i
  have different : dart.snd = a i ∨ dart.snd = b i := by
    by_cases zero : index = 0
    · left
      simpa [zero] using eq.symm
    · right
      have last : index = (shorts i).length := by omega
      simpa [last] using eq.symm
  have lengthBound := remaining i
  have shortEnough : (shorts i).length + 1 < q := by omega
  rcases different with first | last
  · exact even_square_with_endpoint_attachment delays large order main (shorts i) mainPath
      (paths i) (disjoint i) ⟨dart.fst, inMain, first ▸ dart.adj⟩ shortEnough (by omega)
  · apply even_square_with_endpoint_attachment delays large order main (shorts i).reverse mainPath
      (paths i).reverse
    · simpa [Walk.support_reverse] using disjoint i
    · exact ⟨dart.fst, inMain, last ▸ dart.adj⟩
    · simpa [Walk.length_reverse] using shortEnough
    · rw [Walk.length_reverse]
      omega

end DelayFour

#print axioms DelayFour.even_square_with_endpoint_attachment
#print axioms DelayFour.connected_even_square_with_short_paths
