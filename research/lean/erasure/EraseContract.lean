import EraseCurve
import EraseHalving

/-!
# Dual contraction and the two endpoints of the interpolation
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

def Contract (W : Finset V) (p : ℝ) (f : Finset V → ℝ) (β : ℝ) :=
  ∀ l : Finset V → ℝ,
    ex W p f (fun X => exp (2 * avg X β l)) ≤
      (ex W p f (fun X => avg X β (fun Y => exp (l Y))))^2

theorem halve_curve (hf : Density W p f) (hb : 0 < β) (hb' : β < 1)
    (hc : Contract W p f β) (hh : Good W h) (hz : z ≤ 1) :
    curve W p f β h z ≤ 2 * curve W p f β h (z/2) := by
  let l := fun Y => z/2 * log (avg Y (level z) h)
  have he : ∀ X, exp (2*avg X β l) = point β z h X := by
    intro X
    unfold l point
    rw [avg_scale,←mul_assoc,show (2:ℝ)*(z/2) = z by ring]
  have ha : ex W p f (fun X => avg X β (fun Y => exp (l Y))) ≤
      ex W p f (point β (z/2) h) := by
    apply hf.le
    intro X hx _
    exact power_avg (hh.restrict hx) hb hb' (level_pos _) (level_le hz)
      (level_half z) (level_le (by linarith))
  have hn : 0 < ex W p f (fun X => avg X β (fun Y => exp (l Y))) :=
    hf.positive (fun _ _ _ => avg_pos hb hb' (fun _ _ => exp_pos _))
  have hd : ex W p f (point β z h) ≤ (ex W p f (point β (z/2) h))^2 := by
    have hu := hc l
    rw [show (fun X => exp (2*avg X β l)) = point β z h from funext he] at hu
    exact hu.trans (pow_le_pow_left₀ hn.le ha _)
  have hu := log_le_log (hf.positive (g:=point β z h) (fun X _ _ => point_pos _ _ _ X)) hd
  rw [log_pow,Nat.cast_ofNat] at hu
  exact hu

theorem endpoints (hf : Density W p f) (hb : 0 < β) (hb' : β < 1)
    (hc : Contract W p f β) (hh : Good W h) :
    ex W p f (point β 1 h) * ex W p f (point β (-1) h) ≤ 1 := by
  have hh' := halve_limit (curve_zero hf β h) (curve_smooth hf hh β)
    (fun _ _ hz => halve_curve hf hb hb' hc hh hz)
  unfold curve at hh'
  rw [←log_mul (hf.positive (g:=point β 1 h) (fun X _ _ => point_pos _ _ _ X)).ne'
    (hf.positive (g:=point β (-1) h) (fun X _ _ => point_pos _ _ _ X)).ne'] at hh'
  apply (log_nonpos_iff (mul_pos (hf.positive (g:=point β 1 h) (fun X _ _ => point_pos _ _ _ X))
    (hf.positive (g:=point β (-1) h) (fun X _ _ => point_pos _ _ _ X))).le).mp
  exact hh'

end
end Flagship.Containers.Routing.Erasure
