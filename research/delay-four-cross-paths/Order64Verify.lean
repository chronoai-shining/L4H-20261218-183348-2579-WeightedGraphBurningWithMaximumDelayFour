import Order64Certificates
import CrossPathCalendar

namespace DelayFour
namespace Order64

open YuWeightedBurning

def pathIndex (i : Fin 64) : Nat :=
  if i.val < 56 then 0 else if i.val < 58 then 1 else if i.val < 60 then 2 else 3

def linkEndpoint (y : Fin 8) : Fin 64 := ⟨56 + y.val, by omega⟩

def longEndpoint (x : Fin 56) : Fin 64 := ⟨x.val, by omega⟩

def edge (x : Fin 56) (y : Fin 8) (i j : Fin 64) : Prop :=
  (pathIndex i = pathIndex j ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) ∨
    (i = longEndpoint x ∧ j = linkEndpoint y) ∨ (j = longEndpoint x ∧ i = linkEndpoint y)

instance (x : Fin 56) (y : Fin 8) (i j : Fin 64) : Decidable (edge x y i j) := by
  unfold edge
  infer_instance

def step (x : Fin 56) (y : Fin 8) (i j : Fin 64) : Prop := i = j ∨ edge x y i j

instance (x : Fin 56) (y : Fin 8) (i j : Fin 64) : Decidable (step x y i j) := by
  unfold step
  infer_instance

private def certificate (x : Fin 56) (y : Fin 8) : Nat × Nat × Nat :=
  (order64Certificates[y.val]!)[x.val]!

private def source (x : Fin 56) (y : Fin 8) (age : Fin 16) : Fin 64 :=
  ⟨(certificate x y).1 / 64 ^ age.val % 64, Nat.mod_lt _ (by decide)⟩

private def ageFor (x : Fin 56) (y : Fin 8) (i : Fin 64) : Fin 16 :=
  ⟨(certificate x y).2.1 / 16 ^ i.val % 16, Nat.mod_lt _ (by decide)⟩

private def route (x : Fin 56) (y : Fin 8) (i : Fin 64) : Nat → Fin 64
  | 0 => source x y (ageFor x y i)
  | t + 1 => ⟨(certificate x y).2.2 / 64 ^ (3 * i.val + t) % 64, Nat.mod_lt _ (by decide)⟩

private def valid (x : Fin 56) (y : Fin 8) (i : Fin 64) : Prop :=
  let p := route x y i
  step x y (p 0) (p 1) ∧ step x y (p 1) (p 2) ∧ step x y (p 2) (p 3) ∧
    p ((ageFor x y i).val / 4) = i

private instance (x : Fin 56) (y : Fin 8) (i : Fin 64) : Decidable (valid x y i) := by
  unfold valid
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem verified (x : Fin 56) (y : Fin 8) (i : Fin 64) : valid x y i := by
  revert x i
  fin_cases y <;> decide +kernel

private theorem active_later {V : Type*} {G : SimpleGraph V} {w : V → Nat}
    {S : Calendar V} {a b : Nat} {v : V}
    (h : ActiveBy G w S a v) (le : a ≤ b) : ActiveBy G w S b v := by
  cases h with
  | source h ht => exact .source h (ht.trans le)
  | transmit h e ht => exact .transmit h e (ht.trans le)

/-- The certificates consume one source in each round and exhibit a route
short enough for every vertex, for every possible boundary edge. -/
theorem legal_calendar_of_template_map {V : Type*} {G : SimpleGraph V} {w : V → Nat}
    (delays : ∀ v, w v ≤ 4) (x : Fin 56) (y : Fin 8)
    (vertex : Fin 64 → V) (covers : Function.Surjective vertex)
    (arcs : ∀ i j, edge x y i j → G.Adj (vertex i) (vertex j)) :
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S 16 := by
  let S : Calendar V := fun t => if h : t < 16 then
    some (vertex (source x y ⟨15 - t, by omega⟩)) else none
  apply (completes_iff_legal_completes G w 16).mp
  refine ⟨S, fun v => ?_⟩
  obtain ⟨i, rfl⟩ := covers v
  let age := (ageFor x y i).val
  have ageRange : age < 16 := (ageFor x y i).isLt
  have sourceEq : S (15 - age) = some (vertex (route x y i 0)) := by
    have time : 15 - age < 16 := by omega
    have invert : 15 - (15 - age) = age := by omega
    simp only [S, time, dite_eq_left, route]
    exact congrArg (some ∘ vertex ∘ source x y) (Fin.ext invert)
  obtain ⟨h₀,h₁,h₂,last⟩ := verified x y i
  have routeSteps (t : Nat) (ht : t < 3) :
      step x y (route x y i t) (route x y i (t + 1)) := by
    interval_cases t
    · exact h₀
    · exact h₁
    · exact h₂
  have active (t : Nat) (lt : t ≤ 3) :
      ActiveBy G w S (16 - age + 4 * t) (vertex (route x y i t)) := by
    induction t with
    | zero => exact .source sourceEq (by omega)
    | succ t ih =>
      have prior := ih (by omega)
      rcases routeSteps t (by omega) with same | adj
      · rw [← same]
        exact active_later prior (by omega)
      · exact .transmit prior (arcs _ _ adj) (by
          have delay := delays (vertex (route x y i t))
          omega)
  have atTarget := active (age / 4) (by omega)
  change route x y i (age / 4) = i at last
  rw [last] at atTarget
  exact active_later atTarget (by omega)

end Order64
end DelayFour

#print axioms DelayFour.Order64.legal_calendar_of_template_map
