import ConfidenceCorrection

/-!
# Bounding the exceptional event of using a singleton site
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {ι : Type*} [DecidableEq ι] {e : V ↪ ι} {z₀ : ι → ℝ} {R : Graph ι}
variable {γ ρ θ ξ : ℝ}

def uses_site (H : Graph V) (S X : Finset V) :=
  if Disjoint S X then (0:ℝ) else okay H X

def mistake (H : Graph V) (S X : Finset V) :=
  |okay H X - if Disjoint S X then (1:ℝ) else 0|

theorem on_block (hw : ∀ v, 0 < w v) (ht : 0 ≤ t) (hs : S ⊆ W)
    (hb : ∀ v ∈ S, survive (branch H S v) (W \ S) w t ≤ Real.exp (-x)) :
    mean W w t (uses_site H S) ≤ Real.exp (-x) := by
  have hd : Disjoint S (W \ S) := disjoint_sdiff_self_right
  rw [←union_sdiff_of_subset hs,Profile.blocks hd]
  apply le_trans _ (Profile.fixed S w t _).le
  apply Profile.monotone ht (fun v _ => (hw v).le)
  intro X _
  by_cases h : Disjoint S X
  · apply le_trans _ (Profile.fixed (W \ S) w t _).le
    apply Profile.monotone ht (fun v _ => (hw v).le)
    intro Y hy
    simp only [uses_site,if_pos (disjoint_union_right.mpr ⟨h,hd.mono_right hy⟩)]
    exact (Real.exp_pos _).le
  obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp h
  apply le_trans _ (hb v hv)
  have he : (fun Y => uses_site H S (X ∪ Y)) = (fun Y => okay H (X ∪ Y)) := by
    ext Y
    exact if_neg (fun hh : Disjoint S (X ∪ Y) => h (disjoint_union_right.mp hh).1)
  rw [he]
  exact project hw ht (fun _ _ hh => invokes hv' hh)

theorem marked (hr : ranked H W k) (hw : ∀ v, 0 < w v) (ht : 0 ≤ t)
    (hb : 1 ≤ b) (hp : Envelope W w k t b x)
    (hg : Covers G H) (ho : Costly H (fun v => b*w v) (Fragments.price (fun v => b*w v) G)) :
    mean W w t (uses_site H (sites G W)) ≤ Real.exp (-x) := by
  apply on_block hw ht (sites_in _ _)
  intro v hv
  by_cases he : ∅ ∈ branch H (sites G W) v
  · rw [null he]; exact (Real.exp_pos _).le
  have hw' (u) := mul_pos (show 0 < b by linarith) (hw u)
  simpa only [mul_one] using hp _ sdiff_subset _ (branch_rank hr he) 1 zero_le_one le_rfl
    (private_cost hw' hg ho hv)

theorem error_identity (hs : S ⊆ W) (w : V → ℝ) (H : Graph V) (t : ℝ) :
    mean W w t (mistake H S) =
      Real.exp (-(t*∑ v ∈ S, w v)) - survive H W w t + 2*mean W w t (uses_site H S) := by
  let f (X : Finset V) := if Disjoint S X then (1:ℝ) else 0
  have he : mistake H S = fun X => 1*(1*f X+(-1)*okay H X) + 2*uses_site H S X := by
    ext X
    unfold mistake f uses_site okay
    split_ifs <;> norm_num
  have hm : mean W w t f = Real.exp (-(t*∑ v ∈ S, w v)) := Profile.missing hs w t
  rw [he,Profile.linear,Profile.linear,hm,survive];ring

end
end Flagship.Containers.Routing.Precision
