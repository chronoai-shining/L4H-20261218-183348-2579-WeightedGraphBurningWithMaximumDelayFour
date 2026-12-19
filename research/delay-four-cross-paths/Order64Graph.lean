import Order64Verify
import CrossPathGraph

namespace DelayFour
namespace Order64

open YuWeightedBurning

variable {V : Type*} {G : SimpleGraph V} {w : V → Nat}

private def label (main one two four : Nat → V) (i : Fin 64) : V :=
  if i.val < 56 then main i.val
  else if i.val < 58 then one (i.val - 56)
  else if i.val < 60 then two (i.val - 58)
  else four (i.val - 60)

private theorem adjacent_inside
    (main one two four : Nat → V)
    (mainAdj : ∀ i < 55, G.Adj (main i) (main (i + 1)))
    (oneAdj : ∀ i < 1, G.Adj (one i) (one (i + 1)))
    (twoAdj : ∀ i < 1, G.Adj (two i) (two (i + 1)))
    (fourAdj : ∀ i < 3, G.Adj (four i) (four (i + 1)))
    {i j : Fin 64} (same : pathIndex i = pathIndex j) (next : i.val + 1 = j.val) :
    G.Adj (label main one two four i) (label main one two four j) := by
  by_cases i0 : i.val < 56
  · have j0 : j.val < 56 := by
      by_contra! h
      simp [pathIndex, i0, show ¬ j.val < 56 by omega,
        show j.val < 58 by omega] at same
    rw [show label main one two four i = main i.val by simp [label, i0],
      show label main one two four j = main j.val by simp [label, j0], ← next]
    exact mainAdj i.val (by omega)
  by_cases i1 : i.val < 58
  · have j1 : j.val < 58 := by
      by_contra! h
      simp [pathIndex, i0, i1, show ¬ j.val < 56 by omega, show ¬ j.val < 58 by omega,
        show j.val < 60 by omega] at same
    rw [show label main one two four i = one (i.val - 56) by simp [label, i0, i1],
      show label main one two four j = one (j.val - 56) by
        simp [label, show ¬ j.val < 56 by omega, j1],
      show j.val - 56 = (i.val - 56) + 1 by omega]
    exact oneAdj _ (by omega)
  by_cases i2 : i.val < 60
  · have j2 : j.val < 60 := by
      by_contra! h
      simp [pathIndex, i0, i1, i2, show ¬ j.val < 56 by omega, show ¬ j.val < 58 by omega,
        show ¬ j.val < 60 by omega] at same
    rw [show label main one two four i = two (i.val - 58) by simp [label, i0, i1, i2],
      show label main one two four j = two (j.val - 58) by
        simp [label, show ¬ j.val < 56 by omega, show ¬ j.val < 58 by omega, j2],
      show j.val - 58 = (i.val - 58) + 1 by omega]
    exact twoAdj _ (by omega)
  have hj := j.isLt
  rw [show label main one two four i = four (i.val - 60) by simp [label, i0, i1, i2],
    show label main one two four j = four (j.val - 60) by
      simp [label, show ¬ j.val < 56 by omega, show ¬ j.val < 58 by omega, show ¬ j.val < 60 by omega],
    show j.val - 60 = (i.val - 60) + 1 by omega]
  exact fourAdj _ (by omega)

private theorem covers_labels (main one two four : Nat → V)
    (covers : ∀ v, (∃ i < 56, main i = v) ∨ (∃ i < 2, one i = v) ∨
      (∃ i < 2, two i = v) ∨ (∃ i < 4, four i = v)) :
    Function.Surjective (label main one two four) := by
  intro v
  rcases covers v with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · exact ⟨⟨i,by omega⟩, by simp [label, hi]⟩
  · exact ⟨⟨56+i,by omega⟩, by simp [label, show ¬56+i < 56 by omega, show 56+i < 58 by omega]⟩
  · exact ⟨⟨58+i,by omega⟩, by simp [label, show ¬58+i < 56 by omega, show ¬58+i < 58 by omega,
      show 58+i < 60 by omega]⟩
  · exact ⟨⟨60+i,by omega⟩, by simp [label, show ¬60+i < 56 by omega, show ¬60+i < 58 by omega,
      show ¬60+i < 60 by omega]⟩

theorem order64_last_profile {a b : Fin 4 → V} (path : ∀ i, G.Walk (a i) (b i))
    (connected : G.Connected) (delays : ∀ v, w v ≤ 4)
    (covers : ∀ v, ∃ i, v ∈ (path i).support)
    (different : a 1 ∉ (path 0).support)
    (l₀ : (path 0).length = 55) (l₁ : (path 1).length = 1)
    (l₂ : (path 2).length = 1) (l₃ : (path 3).length = 3) :
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S 16 := by
  let vertex := label (path 0).getVert (path 1).getVert (path 2).getVert (path 3).getVert
  have every (i : Fin 4) (v : V) (h : v ∈ (path i).support) :
      ∃ j < (path i).length + 1, (path i).getVert j = v :=
    walk_index (path i) h
  have surj : Function.Surjective vertex := by
    apply covers_labels
    intro v
    obtain ⟨i, hv⟩ := covers v
    fin_cases i
    · exact Or.inl (by simpa [l₀] using every 0 v hv)
    · exact Or.inr (Or.inl (by simpa [l₁] using every 1 v hv))
    · exact Or.inr (Or.inr (Or.inl (by simpa [l₂] using every 2 v hv)))
    · exact Or.inr (Or.inr (Or.inr (by simpa [l₃] using every 3 v hv)))
  obtain ⟨walk⟩ := connected.preconnected (a 0) (a 1)
  obtain ⟨dart, _, inside, outside⟩ := walk.exists_boundary_dart
    ({v | v ∈ (path 0).support} : Set V) (path 0).start_mem_support different
  obtain ⟨k, hk, ek⟩ := every 0 dart.fst inside
  rw [l₀] at hk
  let x : Fin 56 := ⟨k,hk⟩
  have labelX : vertex (longEndpoint x) = dart.fst := by
    simpa [vertex, label, longEndpoint, x, hk] using ek
  obtain ⟨side, hside⟩ := covers dart.snd
  have labelY : ∃ y : Fin 8, vertex (linkEndpoint y) = dart.snd := by
    fin_cases side
    · exact False.elim (outside hside)
    · obtain ⟨j, hj, ej⟩ := every 1 dart.snd hside
      rw [l₁] at hj
      refine ⟨⟨j,by omega⟩, ?_⟩
      simpa [vertex, label, linkEndpoint, show ¬56+j < 56 by omega, show 56+j < 58 by omega]
        using ej
    · obtain ⟨j, hj, ej⟩ := every 2 dart.snd hside
      rw [l₂] at hj
      refine ⟨⟨j+2,by omega⟩, ?_⟩
      have hh : 56 + (j + 2) = 58 + j := by omega
      simpa [vertex, label, linkEndpoint, hh, show ¬58+j < 56 by omega,
         show ¬58+j < 58 by omega, show 58+j < 60 by omega] using ej
    · obtain ⟨j, hj, ej⟩ := every 3 dart.snd hside
      rw [l₃] at hj
      refine ⟨⟨j+4,by omega⟩, ?_⟩
      have hh : 56 + (j + 4) = 60 + j := by omega
      simpa [vertex, label, linkEndpoint, hh, show ¬60+j < 56 by omega,
         show ¬60+j < 58 by omega, show ¬60+j < 60 by omega] using ej
  obtain ⟨y, labelY⟩ := labelY
  have adj {i j : Fin 64} (same : pathIndex i = pathIndex j) (next : i.val + 1 = j.val) :
      G.Adj (vertex i) (vertex j) := adjacent_inside (G := G) (path 0).getVert (path 1).getVert
    (path 2).getVert (path 3).getVert
    (fun i hi => (path 0).adj_getVert_succ (by rwa [l₀]))
    (fun i hi => (path 1).adj_getVert_succ (by rwa [l₁]))
    (fun i hi => (path 2).adj_getVert_succ (by rwa [l₂]))
    (fun i hi => (path 3).adj_getVert_succ (by rwa [l₃])) same next
  apply legal_calendar_of_template_map delays x y vertex surj
  intro i j h
  rcases h with ⟨same, next | prev⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact adj same next
  · exact (adj same.symm prev).symm
  · rw [labelX, labelY]
    exact dart.adj
  · rw [labelX, labelY]
    exact dart.adj.symm

end Order64
end DelayFour

#print axioms DelayFour.Order64.order64_last_profile
