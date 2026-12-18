import OverlapMode
import OverlapDisjoint

/-!
# The optimal exponential factor above the critical fraction
-/
namespace Flagship.Binary.Multiplicity
open Finset Function Rate
open scoped Classical
noncomputable section
variable {b t s n h m i j k : ℕ} {L p q x y ρ : ℝ}
variable {F G : CNF (t*b)} {c : Clause (t*b)}
variable {u v : Fin t} {a d e : Fin b}
variable {z : Word t b} {w : Pattern t b} {A : Assignment (t*b)}
variable {P : Finset (Fin (t*b))} {J : Finset (Fin t)}
variable {C : Fin m → CNF (t*b)}

def unitCost (b : ℕ) (x : ℝ) := (1-x)/(1-2/(b:ℝ))
def pairCost (b : ℕ) (x : ℝ) := x/(2/(b:ℝ))

def scale (t b s : ℕ) :=
  unitCost b (s/(t:ℝ))^(t-s) * pairCost b (s/(t:ℝ))^s

theorem parameters (hb : 2 < b) (ht : 0 < t) (hs : s ≤ t) (hr : 2*t ≤ s*b) :
    0 ≤ unitCost b (s/(t:ℝ)) ∧
    unitCost b (s/(t:ℝ)) ≤ pairCost b (s/(t:ℝ)) ∧
    (1-2/b)*unitCost b (s/(t:ℝ)) + (2/b)*pairCost b (s/(t:ℝ)) = 1 := by
  have hb' : (2:ℝ) < b := by exact_mod_cast hb
  have hat : (0:ℝ) < t := by positivity
  have hb₀ : 0 < (b:ℝ) := by positivity
  have h₁ : (2:ℝ)/b < 1 := (div_lt_one hb₀).mpr hb'
  have h₂ : (s:ℝ)/t ≤ 1 := (div_le_one hat).mpr (by exact_mod_cast hs)
  have h₃ : (2:ℝ)/b ≤ s/(t:ℝ) := (div_le_div_iff₀ hb₀ hat).mpr (by exact_mod_cast hr)
  have hu : 0 < 1 - 2/(b:ℝ) := by linarith
  have hp : 0 < 2/(b:ℝ) := by positivity
  unfold unitCost pairCost
  refine ⟨div_nonneg (by linarith) hu.le,?_,?_⟩
  · rw [div_le_div_iff₀ hu hp]
    linarith
  rw [mul_div_cancel₀ _ hu.ne',mul_div_cancel₀ _ hp.ne']
  ring

theorem Scheme.scale_le (h : Scheme C s) (hl : Bounded C L)
    (hb : 2 < b) (ht : 0 < t) (hr : 2*t ≤ s*b) : scale t b s ≤ L := by
  obtain ⟨hx,hy,he⟩ := parameters hb ht (h.max_saving (by omega)) hr
  have hu := h.normal hl (by omega) hx hy
  rwa [he,one_pow,mul_one] at hu

theorem scale_nn (hb : 2 < b) (ht : 0 < t) (hs : s ≤ t) (hr : 2*t ≤ s*b) :
    0 ≤ scale t b s := by
  obtain ⟨hx,hy,_⟩ := parameters hb ht hs hr
  exact mul_nonneg (pow_nonneg hx _) (pow_nonneg (hx.trans hy) _)

end
end Flagship.Binary.Multiplicity
