import DyadMean
import DyadReplace

/-!
# Averaging the joint replacement of the blocked sites
-/
namespace Flagship.Containers.Routing.Precision.Dyad
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}
variable {σ θ η ρ θ₀ B₁ U₀ α₀ b₀ x₀ : ℝ} {y₀ : V}
open Real

theorem off_charge (ho : Loopless H) (hp : 0 < p)
    (hv : v ∈ W) (w : V → ℝ) :
    mean W (fun _ => 1) (-log p)
      (fun X => ∑ y ∈ adj H W v, w y * off {v,y} X) = p^2 * deg H W w v := by
  rw [mean_sum (adj H W v) (fun y X => w y * off {v,y} X),deg,Finset.mul_sum]
  refine sum_congr rfl ?_
  intro y hy
  simp only [Profile.times,off_two hv (adj_sub H W v hy) (distinct ho hy) hp,mul_comm]

def billAt (H : Graph V) (W S : Finset V) (w : V → ℝ) (v : V) (X : Finset V) :=
  w v * ((∑ y ∈ adj H W v \ S, w y) * off {v} X +
    ∑ y ∈ adj H W v, w y * off {v,y} X)

theorem bill_ave (ho : Loopless H) (hp : 0 < p) (hv : v ∈ W)
    (w : V → ℝ) (S : Finset V) :
    mean W (fun _ => 1) (-log p) (billAt H W S w v) =
    p * (w v * ∑ y ∈ adj H W v \ S, w y) + p^2 * (w v * deg H W w v) := by
  unfold billAt
  rw [Profile.times,mean_add,Profile.times,off_one hv hp,off_charge ho hp hv]
  ring

theorem expand_bill (hw : ∀ v, 0 < w v) (H : Graph V) (W S X : Finset V) :
    ∑ v ∈ S \ X, w v * ∑ y ∈ adj H W v \ (S \ (S \ X)), w y ≤
    ∑ v ∈ S, billAt H W S w v X := by
  rw [show S \ X = S.filter (fun v => v ∉ X) by ext;simp,sum_filter]
  apply sum_le_sum
  intro v hv
  unfold billAt
  by_cases h : v ∈ X
  · simp [off,h]
  rw [if_pos h,show off {v} X = 1 by simp [off,h],mul_one]
  apply mul_le_mul_of_nonneg_left _ (hw v).le
  let R := adj H W v
  rw [show R \ (S \ S.filter (fun v => v ∉ X)) = (R \ S) ∪ (R \ X) by
      ext i; simp; tauto]
  have ht : ∑ y ∈ R, w y * off {v,y} X = ∑ y ∈ R \ X, w y := by
    rw [show R \ X = R.filter (fun v => v ∉ X) by ext;simp,sum_filter]
    exact sum_congr rfl (fun y _ => by simp [off,h,mul_ite])
  rw [ht,←sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => (hw i).le)

theorem thin (hr : ranked H W 2) (ho : Loopless H)
    (hw : ∀ v, 0 < w v) (hc : Costly H w T) (hg : Hits G H)
    (hS : singles S ⊆ G) (hs : S ⊆ W) (hp : 0 < p) (hp' : p ≤ 1) :
    p * ∑ v ∈ S, w v ≤ Fragments.price w G - T +
    (p * ∑ v ∈ S, w v * ∑ y ∈ adj H W v \ S, w y) +
    p^2 * ∑ v ∈ S, w v * deg H W w v := by
  have ha (X : Finset V) (_ : X ⊆ W) :=
    (replace_sites hr ho hw hc hg hS (sdiff_subset (t:=X))).trans
      (add_le_add le_rfl (expand_bill hw H W S X))
  have hh := Profile.monotone (neg_nonneg.mpr (log_nonpos hp.le hp'))
    (fun _ _ => zero_le_one) ha
  rw [off_sum hs hp,mean_add,Profile.fixed,
    mean_sum S (fun v X => billAt H W S w v X)] at hh
  apply hh.trans
  rw [Finset.mul_sum,Finset.mul_sum,add_assoc,←sum_add_distrib]
  exact le_of_eq (congrArg (_ + ·) (sum_congr rfl (fun v hv => bill_ave ho hp (hs hv) w S)))

end
end Flagship.Containers.Routing.Precision.Dyad
