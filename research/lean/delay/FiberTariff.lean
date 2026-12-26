import FiberProjection

/-!
# Averaging test prices over all copies
-/
namespace Flagship.Containers.Routing.Fibers
open Finset Function Fragments Real
open Vertex
open Erasure (IdealOn Inside)
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w M T u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

variable {D : Finset (V × ℕ)}

def shared (A : Finset V) (D : Finset (V × ℕ)) := ∀ z ∈ D, z.1 ∉ A

def share (A : Finset V) (a : ℝ) (D : Finset (V × ℕ)) := if shared A D then 1 else a

omit [DecidableEq V] in
theorem cumulative (A : Finset V) (D : Finset (V × ℕ)) (ha : (m:ℝ)*a = 1)
    (hx : 0 ≤ x) : (∑ j ∈ range m, if onPage A j D then x else 0) ≤
      m*(share A a D * x) := by
  unfold share
  split
  next =>
    rw [one_mul,show (m:ℝ)*x = ∑ _j ∈ range m, x by simp]
    exact sum_le_sum fun _ _ => by split <;> first | exact le_rfl | assumption
  next h =>
    rw [←mul_assoc,ha,one_mul]
    unfold shared at h
    push Not at h
    obtain ⟨z,hz,ha⟩ := h
    by_cases hj : z.2 ∈ range m
    · rw [sum_eq_single_of_mem z.2 hj]
      · split <;> first | exact le_rfl | assumption
      intro j _ hne
      exact if_neg fun hp => hne (hp z hz ha).symm
    rw [sum_eq_zero]
    · exact hx
    intro j hm
    apply if_neg
    intro hp
    exact hj (by rw [hp z hz ha]; exact hm)

def tariff (A : Finset V) (a q w b : ℝ) (D : Finset (V × ℕ)) :=
  b * (share A a D * ∏ z ∈ D, rate A q w z)

theorem rate_nn (hq : 0 ≤ q) (hw : 0 ≤ w) (A : Finset V) :
    0 ≤ rate A q w := by
  intro z
  change 0 ≤ split _ _ _ _
  unfold split
  split <;> assumption

theorem pile_lower (ha : (m:ℝ)*a = 1) (hb : 0 ≤ b)
    (hq : 0 ≤ q) (hw : 0 ≤ w) (hl : Vertex.Lower (tagCost A q w) T H) :
    Vertex.Lower (tariff A a q w b) (b*T) (pile A m H) := by
  intro J' hg
  have hm : (0:ℝ) < m := by
    have : m ≠ 0 := by intro he; simp [he] at ha
    positivity
  simp only [tariff,←mul_sum]
  apply mul_le_mul_of_nonneg_left _ hb
  apply le_of_mul_le_mul_left _ hm
  rw [mul_sum]
  have he := sum_le_sum (s:=range m) (fun j hj => row_cost hg (mem_range.mp hj) hq hw hl)
  rw [sum_const,card_range,nsmul_eq_mul,sum_comm] at he
  exact he.trans (sum_le_sum fun D _ => cumulative A D ha
    (prod_nonneg fun z _ => rate_nn hq hw A z))

end
end Flagship.Containers.Routing.Fibers
