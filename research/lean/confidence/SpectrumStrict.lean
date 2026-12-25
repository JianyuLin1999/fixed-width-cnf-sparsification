import SpectrumFinite
import SpectrumUnit

/-!
# Strict and weak prices give the same supremum at every positive time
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

theorem dominate (hr : 1 ≤ r) (hT : 0 < T) (ht : 0 < t)
    (strict : Bool) {b : ℝ}
    (hu : ∀ (W : Finset ℕ) (H : Graph ℕ) (q : ℝ), 0 < q → ranked H W r →
      Costly H (fun _ => q) T → survive H W (fun _ => q) t ≤ b) :
    worst r T t strict ≤ b := by
  refine csSup_le (available hr hT ht strict) ?_
  intro y hy
  obtain ⟨W,H,p,q,hq,hp,hp',he,hr',hc,_,rfl⟩ := hy
  refine (ordinary hq hp hp' H W).trans ?_
  rw [he]
  refine hu W H q hq hr' (lower (fun _ => hq) ?_)
  simpa only [Fragments.price,prod_const] using hc

theorem conventions (hr : 1 ≤ r) (hT : 0 < T) (ht : 0 < t)
    (strict strict' : Bool) :
    worst r T t strict = worst r T t strict' := by
  apply le_antisymm
  · exact dominate hr hT ht strict fun _ _ _ hq ha hc =>
      embed_all (fun _ => hq.le) ha hc ht hT strict'
  exact dominate hr hT ht strict' fun _ _ _ hq ha hc =>
    embed_all (fun _ => hq.le) ha hc ht hT strict

theorem weighted_lub (hr : 1 ≤ r) (hT : 0 < T) (ht : 0 < t) (strict : Bool) :
    IsLUB {y | ∃ (W : Finset ℕ) (H : Graph ℕ) (w : ℕ → ℝ), (∀ v, 0 < w v) ∧
      ranked H W r ∧ Costly H w T ∧ y = survive H W w t} (worst r T t strict) := by
  constructor
  · rintro _ ⟨W,H,w,hw,ha,hc,rfl⟩
    exact embed_all (fun v => (hw v).le) ha hc ht hT strict
  intro b hb
  exact dominate hr hT ht strict fun W H q hq ha hc =>
    hb ⟨W,H,fun _ => q,fun _ => hq,ha,hc,rfl⟩

end
end Flagship.Containers.Routing.Precision.Spectrum
