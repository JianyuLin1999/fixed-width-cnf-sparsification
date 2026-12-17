import EditorMaps

/-!
# The sum of link activation probabilities and its scaling
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


def alerts (W : Finset V) (J : V → Graph V) (X : Finset V) :=
  ∑ v ∈ W, fired (J v) (insert v X)

def pressure (W : Finset V) (a : ℝ) (J : V → Graph V) :=
  law W a (alerts W J)

omit [DecidableEq V] in
theorem law_sum {ι : Type*} (D : Finset ι) (f : ι → Finset V → ℝ) (a : ℝ) (W : Finset V) :
    law W a (fun X => ∑ i ∈ D, f i X) = ∑ i ∈ D, law W a (f i) := by
  simp only [law,op,mul_sum]
  rw [sum_comm,sum_div]

omit [DecidableEq V] in
theorem law_scale (W : Finset V) (a x : ℝ) (f : Finset V → ℝ) :
    law W a (fun X => x*f X) = x * law W a f := by
  unfold law op
  rw [mul_div_assoc',mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq V] in
theorem fired_mono (H : Graph V) : Monotone (fired H) := by
  intro X Y h
  have hh : Legal H Y → Legal H X := fun hl E hm e => hl E hm (e.trans h)
  by_cases hl : Legal H Y
  · simp [fired,okay,hl,hh hl]
  · by_cases hl' : Legal H X <;> simp [fired,okay,hl,hl']

theorem alerts_mono (W : Finset V) (J : V → Graph V) : Monotone (alerts W J) :=
  fun _ _ hs => sum_le_sum fun _ _ => fired_mono _ (insert_subset_insert _ hs)

theorem notice (hv : v ∈ W) (h : ∀ E ∈ H, v ∈ E) (a : ℝ) :
    hit W a H = chance a * law W a (fun X => fired H (insert v X)) := by
  have hz : law (W.erase v) a (fired H) = 0 := by
    rw [←law_const (W.erase v) a 0]
    apply law_congr
    intro X hx
    have hh : Legal H X :=
      fun E he hs => notMem_erase v W (hx (hs (h E he)))
    simp [fired,okay,hh]
  rw [←fired_law]
  conv_lhs => rw [←insert_erase hv,law_insert (notMem_erase v W),hz]
  conv_rhs => rw [←insert_erase hv,law_insert (notMem_erase v W)]
  simp only [insert_idem]
  ring

theorem pressure_cost (a : ℝ) {J : V → Graph V} (hj : Points W H J) :
    charge W a J = chance a * pressure W a J := by
  unfold pressure alerts
  rw [charge_eq,law_sum W (fun v X => fired (J v) (insert v X)),mul_sum]
  exact sum_congr rfl fun v hv => notice hv (fun E he => (hj.2 v hv E he).1) a



end
end Flagship.Containers.Routing
