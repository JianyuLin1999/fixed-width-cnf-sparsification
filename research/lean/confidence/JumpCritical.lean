import JumpTransition

/-!
# Limit on the inverse-time scale in every rank above two
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Onset
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {L R S₀ : Finset I} {i₀ j₀ : I} {u : I → ℝ} {f g : Finset I → ℝ}
open Filter Topology

theorem critical (hM : 2 ≤ m) {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 (theta m)))
    (hx : Tendsto (fun t => t*(theta m-f t)) atTop (𝓝 x)) (strict : Bool) :
    Tendsto (fun t => exp (t*f t) * worst (m+1) (f t) t strict) atTop
      (𝓝 ((m:ℝ)+1 + exp (-((m:ℝ)*max 0 x)))) := by
  obtain ⟨ε,C,η,L,hε,_,hη,hL,h⟩ := transition hM
  have ha : 1 < theta m := by unfold theta; exact lt_add_of_pos_right _ (by positivity)
  have hb : theta m < theta m+ε := lt_add_of_pos_right _ hε
  let z (t : ℝ) := (m:ℝ)+1 + exp (-((m:ℝ)*max 0 (t*(theta m-f t))))
  have hz : Tendsto z atTop (𝓝 ((m:ℝ)+1 + exp (-((m:ℝ)*max 0 x)))) :=
    tendsto_const_nhds.add (Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x:=(m:ℝ))).mul ((tendsto_const_nhds (x:=(0:ℝ))).max hx)).neg)
  have hm : Tendsto (fun t => exp (t*f t) * worst (m+1) (f t) t strict - z t) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (decay hη C)
      (.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop L,
      hf.eventually (Ioi_mem_nhds ha),
      hf.eventually (Iio_mem_nhds hb)] with t ht hl hu
    have h₀ := h (f t) (le_of_lt hl) (le_of_lt hu) t ht strict
    have he : t*max 0 (gapAt m (f t)) = (m:ℝ)*max 0 (t*(theta m-f t)) := by
      rw [mul_max_of_nonneg _ _ (hL.trans_le ht).le,mul_max_of_nonneg _ _ (Nat.cast_nonneg (α:=ℝ) m),
        mul_zero,mul_zero,show t*(gapAt m (f t)) = m*(t*(theta m-f t)) by rw [gap_eq (by omega)]; ring]
    rw [he] at h₀
    simpa only [Real.norm_eq_abs,z] using h₀
  simpa only [sub_add_cancel,zero_add] using hm.add hz

theorem inverse_time (hM : 2 ≤ m) (x : ℝ) (strict : Bool) :
    Tendsto (fun t => exp (t*(theta m-x/t)) * worst (m+1) (theta m-x/t) t strict) atTop
      (𝓝 ((m:ℝ)+1 + exp (-((m:ℝ)*max 0 x)))) := by
  refine critical hM (f:=fun t => theta m-x/t) ?_ ?_ strict
  · simpa only [sub_zero] using
      (tendsto_const_nhds (x:=theta m)).sub (tendsto_const_nhds.div_atTop
        (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop) : Tendsto (fun t => x / t) atTop (𝓝 0))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [sub_sub_cancel,mul_div_cancel₀ _ ht.ne']

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
