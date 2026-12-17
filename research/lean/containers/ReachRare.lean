import ReachLoad

/-!
# Local control of the entire rare family
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

namespace Sprinkle
variable {f g₀ : Finset V → ℝ} {L K M : ℕ}

open Universality.Pivot
namespace Reach



theorem total_load (ht : 0 ≤ t) (hx : Legal H X) (hh : 1 ≤ h)
    (hn : Near H L) (hs : L * chance t ≤ h)
    (hc : 0 ≤ c) (hu : 16*h*c ≤ 1/2) (s : ℕ) :
    loadSum (rare H W X t c s) H W t X ≤ 32 * (16*h*c) * D H W t X * Z H W t X := by
  have hd := D_nn ht hx W
  have hz := Z_nonneg ht H W X
  have hc' : c ≤ 1/8 := by linarith [mul_le_mul_of_nonneg_right hh hc]
  let A := rare H W X t c s
  have hr := rare_rank H W X t c s
  rw [loadSum,bySize (A:=A) (fun F hf => ⟨(hr F hf).1,(hr F hf).2.2⟩)]
  refine le_trans (b:=∑ i ∈ range s,16*(16*h*c)^(i+1)*D H W t X*Z H W t X)
    (sum_le_sum fun i _ => ?_) ?_
  · refine level ht hx hh ((rare_near hn W X t c s).down
      (fun F hf => ⟨F,(mem_filter.mp hf).1,Subset.rfl⟩)) hs (by omega) hc hc' fun F hf => ?_
    obtain ⟨hF,hk⟩ := mem_filter.mp hf
    refine ⟨(hr F hF).2.1,hk,?_⟩
    rw [←hk]
    exact (mem_filter.mp hF).2.2.2.2.le
  rw [←sum_mul,←sum_mul,←mul_sum]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hd) hz
  linarith [geom (by positivity : 0 ≤ 16*h*c) hu s]

theorem rare_small (hz : 1024 ≤ z) (hh : 16*h ≤ z)
    (he : c = 1/z^4) :
    0 ≤ c ∧ 16*h*c ≤ 1/2 ∧ 4*z*(32*(16*h*c)) ≤ 1/(8*z) := by
  have hz₀ : 0 < z := by linarith
  subst c
  have hl := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 1/z^4)
  refine ⟨by positivity,hl.trans ?_,(mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 32))
    (by positivity : 0 ≤ 4*z)).trans ?_⟩
  · field_simp
    have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1024) hz 3
    linarith
  field_simp
  linarith

theorem rare_local (ht : 0 ≤ t) (ht' : t ≤ 1) (hx : Legal H X)
    (hn : Near H L) (hz : 1024 ≤ z) (hv : 16 * (L * chance t) ≤ z)
    (hu : 0 ≤ u) (ha : 0 ≤ a) (he : u+a = t) (hs : t ≤ z*a)
    (hc : c = 1/z^4) (s : ℕ) :
    D (rare H W X t c s) W u ∅ ≤ (1+1/(8*z))*D H W t X := by
  have hz₀ : 1 ≤ z := by linarith
  obtain ⟨hc₀,hc₁,hc₂⟩ := rare_small hz (by linarith : 16*(z/16) ≤ z)
    hc
  have hl := total_load (W:=W) ht hx (by linarith : 1 ≤ z/16) hn (by linarith) hc₀ hc₁ s
  refine (removal ht hx (rare_rank H W X t c s).base (by positivity) hu
    (thinning_rate hz₀ ht' ha he hs) hl).trans ?_
  linarith [mul_le_mul_of_nonneg_right hc₂ (D_nn ht hx W)]


end Reach
end Sprinkle

end
end Flagship.Containers.Routing
