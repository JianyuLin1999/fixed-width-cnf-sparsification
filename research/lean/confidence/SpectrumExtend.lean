import SpectrumRight

/-!
# Translating a positive price by a compulsory cost
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

theorem pure_lower (hw : ∀ v, 0 < w v) (ht : 0 ≤ t)
    (hp : Pure H W w T B) : exp (-(t*T)) ≤ survive H W w t := by
  have h := Profile.missing hp.1 w t
  rw [hp.2.1] at h
  rw [←h]
  refine Profile.monotone ht (fun v _ => (hw v).le) (fun X _ => ?_)
  split
  · next h => simp [okay,cover_legal hp.2.2 h]
  exact okay_nn _ _

theorem shifted (hw : ∀ v, 0 < w v) (hr : 1 ≤ r)
    (hH : ranked H W r) (hc : Costly H w T) (hT : 0 < T)
    (ha : 0 ≤ a) (ht : 0 < t) (strict : Bool) :
    survive H W w t * exp (-(t*a)) ≤ worst r (T+a) t strict := by
  obtain ⟨U,G,u,g,hu,hG,hd,_,hp⟩ := one_system (feasible_one hr ha)
  let e : V ↪ V ⊕ Row 1 := Embedding.inl
  let d : Row 1 ↪ V ⊕ Row 1 := Embedding.inr
  let z := Sum.elim w u
  have hz : ∀ v, 0 < z v := by rintro (i|j); exact hw i; exact hu j
  have he (v) : z (e v) = w v := rfl
  have hd' (v) : z (d v) = u v := rfl
  have h₀ := rename_rank hH e
  have h₁ := rename_rank hG d
  have h₂ := disjoint_cost h₀.base h₁.base (separate_sides W U)
    (rename_cost hc he hz hH.base) (rename_cost hd hd' hz hG.base) hz
  have h₃ := embed_all (fun v => (hz v).le) (disjoint_rank h₀ h₁)
    h₂ ht (by positivity) strict
  rw [disjoint_law h₀.base h₁.base (separate_sides W U),
    rename_probability e he,rename_probability d hd'] at h₃
  exact (mul_le_mul_of_nonneg_left (pure_lower hu ht.le (hp 0))
    (Profile.safe hH.base ht.le (fun v _ => hw v)).1.le).trans h₃

theorem normalized_mono (hr : 1 ≤ r) (hT : 0 ≤ T) (ht : 0 < t) (hu : T ≤ x)
    (strict : Bool) :
    exp (t*T) * worst r T t strict ≤ exp (t*x) * worst r x t strict := by
  rcases hT.eq_or_lt with hT|hT
  · subst T
    rcases hu.eq_or_lt with rfl|h
    · exact le_rfl
    rw [zero_worst hr ht,mul_zero,exp_zero,one_mul]
    have h₀ := mul_le_mul_of_nonneg_left (advantage hr ht h strict) (exp_pos (t*x)).le
    rwa [←exp_add,add_neg_cancel,exp_zero] at h₀
  rw [←le_div_iff₀' (exp_pos _)]
  refine dominate hr hT ht strict ?_
  intro W H q hq hH hc
  have hs := shifted (fun _ => hq) hr hH hc hT (sub_nonneg.mpr hu) ht strict
  rw [add_sub_cancel] at hs
  have hh := mul_le_mul_of_nonneg_left hs (exp_pos (t*x)).le
  rw [le_div_iff₀' (exp_pos _)]
  rwa [mul_left_comm,←exp_add,show t*x+ -(t*(x-T)) = t*T by ring,mul_comm] at hh

end
end Flagship.Containers.Routing.Precision.Spectrum
