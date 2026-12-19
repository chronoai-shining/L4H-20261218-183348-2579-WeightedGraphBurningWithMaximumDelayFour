import LastProfile
import CrossPathGraph

open scoped BigOperators
namespace DelayFour

open YuWeightedBurning

variable {V : Type*} {G : SimpleGraph V} {w : V → ℕ}

private theorem attach_two
    {main attached two four : ℕ → V} (mainSteps : WalkSteps G main)
    (attachedSteps : WalkSteps G attached) (fourSteps : WalkSteps G four)
    (delays : ∀ v, w v ≤ 4) {q length a b : ℕ}
    (large : 5 ≤ q) (ha : a < length) (hb : b < 2)
    (link : G.Adj (main a) (attached b)) (total : length + 8 = 4 * q ^ 2)
    (covers : ∀ v, (∃ i < length, main i = v) ∨ (∃ i < 2, attached i = v) ∨
      (∃ i < 2, two i = v) ∨ (∃ i < 4, four i = v)) :
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S (4 * q) := by
  let reserved : Finset ℕ := {0,1,2,4}
  have small : reserved ⊆ Finset.range 5 := by decide
  have cap : (∑ j ∈ reserved, oddWidth j) = 6 := by decide
  let retained (j : ℕ) : Option V :=
    if j < 2 then some (two j) else if j = 2 then some (four 3) else some (four 1)
  apply even_square_with_reserved_sources mainSteps attachedSteps delays large ha hb
    (by omega) link reserved small (by rw [cap]; omega) retained
  intro S keeps v hm hs
  rcases ((covers v).resolve_left hm).resolve_left hs with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · have member : i ∈ reserved := by
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> decide
    exact .source (t := 4 * q - 1 - i) (by simpa only [retained, ite_eq_left hi] using keeps i member) (by omega)
  · by_cases last : i = 3
    · subst i
      exact .source (by simpa [retained] using keeps 2 (by decide)) (by omega)
    · refine reach_of_center fourSteps delays (j := 4) (center := 1) (by omega) ?_ ?_ (by omega)
      · simpa [retained] using keeps 4 (by decide)
      · omega

private theorem attach_four
    {main attached left right : ℕ → V} (mainSteps : WalkSteps G main)
    (attachedSteps : WalkSteps G attached)
    (delays : ∀ v, w v ≤ 4) {q length a b : ℕ}
    (large : 5 ≤ q) (ha : a < length) (hb : b < 4)
    (link : G.Adj (main a) (attached b)) (total : length + 8 = 4 * q ^ 2)
    (covers : ∀ v, (∃ i < length, main i = v) ∨ (∃ i < 4, attached i = v) ∨
      (∃ i < 2, left i = v) ∨ (∃ i < 2, right i = v)) :
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S (4 * q) := by
  let reserved := Finset.range 4
  have small : reserved ⊆ Finset.range 5 := by decide
  have cap : (∑ j ∈ reserved, oddWidth j) = 4 := by decide
  let retained (j : ℕ) : Option V :=
    if j < 2 then some (left j) else some (right (j - 2))
  apply even_square_with_reserved_sources mainSteps attachedSteps delays large ha hb
    (by omega) link reserved small (by rw [cap]; omega) retained
  intro S keeps v hm hs
  rcases ((covers v).resolve_left hm).resolve_left hs with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · have member : i ∈ reserved := by simp [reserved]; omega
    exact .source (t := 4 * q - 1 - i) (by simpa only [retained, ite_eq_left hi] using keeps i member) (by omega)
  · have member : i + 2 ∈ reserved := by simp [reserved]; omega
    have notLeft : ¬ i + 2 < 2 := by omega
    exact .source (by simpa [retained, notLeft] using keeps (i + 2) member) (by omega)

theorem even_square_last_profile
    (main left right four : ℕ → V) (mainSteps : WalkSteps G main)
    (leftSteps : WalkSteps G left) (rightSteps : WalkSteps G right) (fourSteps : WalkSteps G four)
    (delays : ∀ v, w v ≤ 4) {q length : ℕ} (large : 5 ≤ q) (total : length + 8 = 4 * q ^ 2)
    (covers : ∀ v, (∃ i < length, main i = v) ∨ (∃ i < 2, left i = v) ∨
      (∃ i < 2, right i = v) ∨ (∃ i < 4, four i = v))
    (boundary : ∃ a < length, (∃ b < 2, G.Adj (main a) (left b)) ∨
      (∃ b < 2, G.Adj (main a) (right b)) ∨ (∃ b < 4, G.Adj (main a) (four b))) :
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S (4 * q) := by
  obtain ⟨a, ha, ⟨b,hb,edge⟩ | ⟨b,hb,edge⟩ | ⟨b,hb,edge⟩⟩ := boundary
  · exact attach_two mainSteps leftSteps fourSteps delays large ha hb edge total covers
  · exact attach_two (two := left) mainSteps rightSteps fourSteps delays large ha hb edge total (by
      intro v
      rcases covers v with m | l | r | f
      · exact Or.inl m
      · exact Or.inr (Or.inr (Or.inl l))
      · exact Or.inr (Or.inl r)
      · exact Or.inr (Or.inr (Or.inr f)))
  · exact attach_four (left := left) (right := right) mainSteps fourSteps delays large ha hb edge total (by
      intro v
      rcases covers v with m | l | r | f
      · exact Or.inl m
      · exact Or.inr (Or.inr (Or.inl l))
      · exact Or.inr (Or.inr (Or.inr r))
      · exact Or.inr (Or.inl f))

/-- A connected graph at order at least 100 with a disjoint cover of path
sizes (n-8, 2, 2, 4) meets Yu's delay-four deadline. -/
theorem connected_even_square_last_profile {V : Type*} [Fintype V]
    {G : SimpleGraph V} {w : V → ℕ} (connected : G.Connected)
    (delays : ∀ v, w v ≤ 4) {q : ℕ} (large : 5 ≤ q)
    (order : Fintype.card V = 4 * q ^ 2)
    {a b : Fin 4 → V} (path : ∀ i, G.Walk (a i) (b i))
    (simple : ∀ i, (path i).IsPath)
    (disjoint : ∀ i j, i ≠ j → ∀ v ∈ (path i).support, v ∉ (path j).support)
    (covers : ∀ v, ∃ i, v ∈ (path i).support)
    (l₁ : (path 1).length = 1) (l₂ : (path 2).length = 1) (l₃ : (path 3).length = 3) :
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S (4 * q) := by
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
  have total : ((path 0).length + 1) + 8 = 4 * q ^ 2 := by
    have card := congrArg Finset.card union_eq
    rw [Finset.card_biUnion pairwise] at card
    simpa [supports, List.toFinset_card_of_nodup (simple _).support_nodup, order,
      Fin.sum_univ_four, l₁, l₂, l₃, Nat.add_assoc] using card
  have every (i : Fin 4) (v : V) (h : v ∈ (path i).support) :
      ∃ j < (path i).length + 1, (path i).getVert j = v :=
    walk_index (path i) h
  have outside : a 1 ∉ (path 0).support :=
    fun h => disjoint 0 1 (by decide) _ h ((path 1).start_mem_support)
  obtain ⟨walk⟩ := connected.preconnected (a 0) (a 1)
  obtain ⟨dart, _, hfst, hsnd⟩ := walk.exists_boundary_dart
    ({v | v ∈ (path 0).support} : Set V) (path 0).start_mem_support outside
  obtain ⟨ia, ha, hea⟩ := every 0 dart.fst hfst
  apply even_square_last_profile (path 0).getVert (path 1).getVert (path 2).getVert
    (path 3).getVert (walk_steps _) (walk_steps _) (walk_steps _) (walk_steps _) delays large total
  · intro v
    obtain ⟨i, hi⟩ := covers v
    fin_cases i
    · exact Or.inl (every 0 v hi)
    · exact Or.inr (Or.inl (by simpa [l₁] using every 1 v hi))
    · exact Or.inr (Or.inr (Or.inl (by simpa [l₂] using every 2 v hi)))
    · exact Or.inr (Or.inr (Or.inr (by simpa [l₃] using every 3 v hi)))
  · obtain ⟨i, hi⟩ := covers dart.snd
    refine ⟨ia, ha, ?_⟩
    fin_cases i
    · exact False.elim (hsnd hi)
    · obtain ⟨j, hj, hej⟩ := every 1 dart.snd hi
      exact Or.inl ⟨j, by simpa [l₁] using hj, by rw [hea, hej]; exact dart.adj⟩
    · obtain ⟨j, hj, hej⟩ := every 2 dart.snd hi
      exact Or.inr (Or.inl ⟨j, by simpa [l₂] using hj, by rw [hea, hej]; exact dart.adj⟩)
    · obtain ⟨j, hj, hej⟩ := every 3 dart.snd hi
      exact Or.inr (Or.inr ⟨j, by simpa [l₃] using hj, by rw [hea, hej]; exact dart.adj⟩)

end DelayFour

#print axioms DelayFour.even_square_last_profile
#print axioms DelayFour.connected_even_square_last_profile
