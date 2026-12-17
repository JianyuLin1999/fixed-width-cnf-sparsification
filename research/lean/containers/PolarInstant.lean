import PolarCost
import ResponseIntegral

/-!
# The derivative counts exactly the blocked vertices under conditioning
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Shadow
variable {X Z : Finset V} {L : Finset V → Finset V → Prop}
variable {u z : Finset V × Finset V}

def stops (H : Graph V) (v : V) (X : Finset V) :=
  bit (Legal H X ∧ ¬Legal H (insert v X))

theorem stop_cost (H : Graph V) (v : V) (X : Finset V) :
    stops H v X = okay H X - okay H (insert v X) := by
  by_cases h : Legal H (insert v X)
  · have hh : Legal H X := fun E he hx => h E he (hx.trans (subset_insert _ _))
    simp [stops,bit,h,hh,okay]
  · by_cases h' : Legal H X <;> simp [stops,bit,h,h',okay]

omit [DecidableEq V] in
theorem split_mean (W : Finset V) (a : ℝ) (f g : Finset V → ℝ) :
    law W a (fun X => f X - g X) = law W a f - law W a g := by
  simpa only [neg_one_mul,←sub_eq_add_neg] using law_plus W a (-1) f g

theorem fixing (hv : v ∈ W) (a : ℝ) (f : Finset V → ℝ) :
    law W a (fun X => f X * bit (v ∈ X)) =
      chance a * law W a (fun X => f (insert v X)) := by
  have hh : v ∉ W.erase v := notMem_erase _ _
  rw [←insert_erase hv,law_insert hh,law_insert hh]
  have hn : law (W.erase v) a (fun X => f X * bit (v ∈ X)) = 0 := by
    refine (law_congr (g:=fun _ => 0) ?_ a).trans (law_const ..)
    intro X hx
    simp [bit, show v ∉ X from fun h => hh (hx h)]
  rw [hn]
  simp only [bit,mem_insert_self,if_true,mul_one,insert_idem]
  ring

theorem count_fixed (H : Graph V) (W : Finset V) (a : ℝ) :
    law W a (fun X => okay H X * countOn W X) =
      chance a * ∑ v ∈ W, law W a (fun X => okay H (insert v X)) := by
  have he (X : Finset V) : countOn W X = ∑ v ∈ W, bit (v ∈ X) := by
    rw [countOn, show W ∩ X = W.filter (fun v => v ∈ X) by ext; simp, ←sum_boole]
    exact sum_congr rfl fun v _ => by by_cases h : v ∈ X <;> simp [bit,h]
  simp only [he,mul_sum]
  rw [law_sum W (fun v X => okay H X * bit (v ∈ X))]
  exact sum_congr rfl fun _ h => fixing h _ _

theorem instant_eq (hb : Based H W) (ha : 0 < a) :
    ∑ v ∈ W, law W a (stops H v) = accept W a (Legal H) * instant H W a := by
  have hp : 0 < accept W a (Legal H) := (log_okay (fun E he => (hb E he).1) ha.le W).1
  have hc := chance_pos ha
  have hr (v : V) : law W a (stops H v) = accept W a (Legal H) -
      law W a (fun X => okay H (insert v X)) := by
    simp only [funext (stop_cost H v),split_mean,accept,show testFn (Legal H) = okay H from rfl]
  simp only [hr,sum_sub_distrib,sum_const,nsmul_eq_mul]
  rw [instant,saving,count_mean,show testFn (Legal H) = okay H from rfl,count_fixed]
  field_simp

end Shadow

end
end Flagship.Containers.Routing
