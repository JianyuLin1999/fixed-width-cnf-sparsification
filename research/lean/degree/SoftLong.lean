import SoftQuoteMean
import ChainCost

/-!
# An untruncated bound from length-weighted pair incidences
-/
namespace Flagship.Containers.Routing.Soft
open Finset Function Fragments Shadow
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A B G : Graph V}
variable {W X Y Z E F S T P R : Finset V} {v : V} {f g : Finset V → ℝ}
variable {a b t x q u c y δ : ℝ} {k n m d : ℕ}

/-- No edge count, degree or maximum size enters the conclusion. -/
theorem tilted (hb : Based H W) (hl : Light H x) (hn : ∀ S ∈ H, 5 ≤ S.card)
    (hx : 0 < x) (hu : x ≤ 1) (hq : 0 < q) (ht : 0 < t)
    (hr : 256*q ≤ t*x^2) (ht' : t ≤ 1) :
    Half.τ q H ≤ (9/4*q/t)*cost W (energy H x) t := by
  let f := energy H x
  have hf : Monotone f := monotone H hx.le
  obtain ⟨a,ha,ha',h⟩ := choose_rate (energy_nn H hx.le) W ht
  have hp : 0 < a := lt_of_le_of_lt (by positivity) ha
  have hz := positive W hp.le f
  have hqx : q ≤ x := by
    have h₁ : t*x^2 ≤ x := (mul_le_of_le_one_left (sq_nonneg _) ht').trans
      (sq_le hx.le hu)
    linarith
  have h₀ := law_mono hp.le (W:=W) (fun X _ => proposed hb hl hx hu hq hqx X)
  change law W a (fun X => Half.τ q H * wt f X) ≤
    law W a (fun X => q * ((hot f W X).card * wt f X) + ∑ S ∈ H, quote q x f S X) at h₀
  rw [law_scale,law_add',law_scale] at h₀
  have h₁ := (hot_mean hf W hp).trans (mul_le_mul_of_nonneg_right h hz.le)
  have h₂ := (total_mean hb hn hx hq ht hr ha.le (ha'.le.trans ht')).trans
    (mul_le_mul_of_nonneg_left ((budget W hp.le f).trans
      (mul_le_mul_of_nonneg_right (cost_mono hf W hp.le ha'.le) hz.le)) (by positivity))
  refine le_of_mul_le_mul_right (h₀.trans ?_) hz
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ hq.le) h₂).trans_eq (by unfold f; ring)

theorem long (hb : Based H W) (hl : Light H x) (hn : ∀ S ∈ H, 5 ≤ S.card)
    (hx : 0 < x) (hu : x ≤ 1) (hq : 0 < q)
    (hr : 256*q ≤ t*x^2) (ht' : t ≤ 1) :
    Pays H W q t (t/(9/4*q)) := by
  have ht := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hr) (sq_nonneg x)
  have h := (tilted hb hl hn hx hu hq ht hr ht').trans
    (mul_le_mul_of_nonneg_left (below hb ht.le (fun _ h => zero h x)) (by positivity))
  obtain ⟨G,hg,he,_⟩ := Half.optimal hb q
  refine ⟨G,hg,?_⟩
  rw [he]
  exact (mul_le_mul_of_nonneg_left h (show 0 ≤ t/(9/4*q) by positivity)).trans_eq
    (by rw [←mul_assoc];field_simp)

end
end Flagship.Containers.Routing.Soft
