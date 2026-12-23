import ShallowMass

/-!
# A differential comparison independent of edge size for laminar traces
-/
namespace Flagship.Containers.Routing.Traces
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G : Graph V} {W X C U E F S T Z : Finset V} {v : V}
variable {q p x y t a b c w D δ : ℝ} {m d k n i j : ℕ}


theorem Laminar.series (hl : Laminar H) (he : E ∈ H) (hs : C ⊆ E)
    (hx : 0 ≤ x) (hh : 2*x < 1) :
    (∑ T ∈ view H C, weight x (T.card-1)) ≤
      C.card*(3/8)*(2*x)/(1-2*x) := by
  rw [by_size H C _ (1+C.card) (by omega),sum_range_add]
  simp only [sum_range_one,weight,ite_true,mul_zero,zero_add,
    show ∀ j : ℕ, 1+j ≠ 0 from by omega,ite_false]
  have h (j : ℕ) :
      ((layer H C (1+j+1)).card : ℝ)*(3/8*((↑(1+j:ℕ):ℝ)+1)*(2*x)^(1+j)) ≤
      C.card*(3/8)*(2*x)*(2*x)^j := by
    have hm : ((layer H C (1+j+1)).card : ℝ)*↑(1+j+1:ℕ) ≤ C.card := by
      exact_mod_cast hl.level he hs (1+j+1)
    have ht := mul_le_mul_of_nonneg_right hm
      (show 0 ≤ (3/8)*(2*x)*(2*x)^j by positivity)
    push_cast at *
    rw [pow_add,pow_one]
    linarith only [ht]
  refine (sum_le_sum (fun j _ => h j)).trans ?_
  rw [←mul_sum,le_div_iff₀ (sub_pos.mpr hh),mul_assoc,mul_comm _ (1-2*x)]
  exact (mul_le_mul_of_nonneg_left (geometric (by positivity) C.card)
    (by positivity)).trans_eq (mul_one _)

theorem Laminar.check (hb : Based H W) (hl : Laminar H)
    (hq : 0 < q) (ha : 2*q < a) (hu : a ≤ 1) :
    Pass H W q a ((a-2*q)/(a-5*q/4)) := by
  have hp : 0 < a := lt_trans (by positivity) ha
  have hw : a ≤ odds a := by unfold odds; linarith [Real.add_one_le_exp a]
  have h₀ : 0 < a-5*q/4 := by linarith
  have hh : 2*(q/a) < 1 := by rw [←mul_div_assoc,div_lt_iff₀ hp];linarith
  have hc := div_pos (sub_pos.mpr ha) h₀
  intro Z _
  by_cases h : (core H Z).Nonempty
  · obtain ⟨E,he,hs⟩ := under_edge h
    have ht := by_coeff hb hq.le hp hw (core H Z)
      (f:=weight (q/a)) fun _ ht => layer_cost hq.le hp hu hw (mem_view.mp ht).1
    refine (mul_le_mul_of_nonneg_left (ht.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (hl.series he hs (by positivity) hh) hq.le))) hc.le).trans_eq ?_
    rw [show 1-2*(q/a) = (a-2*q)/a by field_simp]
    have hf := sub_pos.mpr ha
    rw [div_mul_eq_mul_div,div_eq_iff h₀.ne']
    field_simp
    ring
  simp [kernel,not_nonempty_iff_eq_empty.mp h]

end
end Flagship.Containers.Routing.Traces
