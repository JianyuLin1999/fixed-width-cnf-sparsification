import PeakCount

/-!
# Controlling the tilted event using a private link
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}
variable {γ ρ θ ξ η ζ μ σ : ℝ}

omit [DecidableEq V] in
theorem extract_mean (W : Finset V) (w : V → ℝ) (t a : ℝ) (f : Finset V → ℝ) :
    mean W w t (fun X => a*f X) = a*mean W w t f := by
  simpa only [zero_mul,add_zero] using Profile.linear W w t a 0 f f

theorem private_mark (hw : ∀ v, 0 < w v) (ht : 0 ≤ t) (H : Graph V)
    (hb : ∀ v ∈ S, survive (branch K S v) (W \ S) w t ≤ Real.exp (-x))
    (X : Finset V) :
    mean (W \ S) w t (fun Y => uses_site (H ∪ K) S (X ∪ Y)) ≤ Real.exp (-x) := by
  by_cases h : Disjoint S X
  · apply le_trans _ (Profile.fixed (W \ S) w t _).le
    apply Profile.monotone ht (fun v _ => (hw v).le)
    intro Y hy
    have hd : Disjoint S (W \ S) := disjoint_sdiff_self_right
    rw [uses_site,if_pos (disjoint_union_right.mpr ⟨h,hd.mono_right hy⟩)]
    exact (Real.exp_pos _).le
  obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp h
  have he : (fun Y => uses_site (H ∪ K) S (X ∪ Y)) = fun Y => okay (H ∪ K) (X ∪ Y) := by
    ext Y
    exact if_neg (fun hh : Disjoint S (X ∪ Y) => h (disjoint_union_right.mp hh).1)
  rw [he]
  refine le_trans (project hw ht ?_) (hb v hv)
  intro Y _ hy
  exact invokes hv' (fun E he => hy E (mem_union_right _ he))

theorem rare (hw : ∀ v, 0 < w v) (ht : 0 < t) (ha : 0 ≤ a) (hs : S ⊆ W)
    (hb : ∀ v ∈ S, survive (branch K S v) (W \ S) w t ≤ Real.exp (-x))
    (H : Graph V) (he : s = ∑ v ∈ S, w v) :
    mean W w t (fun X => Real.exp (-a*countRate w t (S ∩ X)) * uses_site (H ∪ K) S X) ≤
      Real.exp (-x) * Real.exp (-(t*s) + Real.exp (-a)*t*s) := by
  have hd : Disjoint S (W \ S) := disjoint_sdiff_self_right
  rw [←union_sdiff_of_subset hs,Profile.blocks hd]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (moment hw ht ha S s he) (Real.exp_pos _).le)
  rw [←extract_mean]
  refine Profile.monotone ht.le (fun v _ => (hw v).le) ?_
  intro X hx
  rw [mul_comm (Real.exp (-x))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (private_mark hw ht.le H hb X) (Real.exp_pos _).le)
  rw [←extract_mean]
  refine (Profile.same ?_ w t).le
  intro Y hy
  rw [inter_union_distrib_left,inter_eq_right.mpr hx,
    disjoint_iff_inter_eq_empty.mp (hd.mono_right hy),union_empty]

end
end Flagship.Containers.Routing.Precision
