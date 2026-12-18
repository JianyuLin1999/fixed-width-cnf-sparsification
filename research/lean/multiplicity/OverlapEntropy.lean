import OverlapSharp

/-!
# Relative entropy and the boundary cases of the rate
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
open Filter Topology

def part (p x : ℝ) := x * Real.log (x / p)
def entropy (p x : ℝ) := part p x + part (1-p) (1-x)
def rate (b : ℕ) (x : ℝ) := entropy (2/b) (max (2/b) x)

def base (t b s : ℕ) := if s*b ≤ 2*t then (1:ℝ) else scale t b s
def optimum (t b s : ℕ) := sInf (prices t b s)

theorem part_continuous (h : 0 < p) : Continuous (part p) := by
  have he : part p = fun x => p * ((x/p) * Real.log (x/p)) := by
    funext x
    unfold part
    rw [←mul_assoc,mul_div_cancel₀ _ h.ne']
  rw [he]
  exact continuous_const.mul (Real.continuous_mul_log.comp (continuous_id.div_const _))

theorem rate_continuous (hb : 2 < b) : Continuous (rate b) := by
  have h : (2:ℝ) < b := by exact_mod_cast hb
  have hp : (0:ℝ) < 2/b := by positivity
  have hq : (0:ℝ) < 1-2/b := sub_pos.mpr ((div_lt_one (by positivity)).mpr h)
  have hm : Continuous (fun x : ℝ => max ((2:ℝ)/b) x) := continuous_const.max continuous_id
  exact ((part_continuous hp).comp hm).add
    ((part_continuous hq).comp (continuous_const.sub hm))

theorem rate_low (hb : 2 < b) (hx : x ≤ 2/b) : rate b x = 0 := by
  have h : (2:ℝ) < b := by exact_mod_cast hb
  have hp : (0:ℝ) < 2/b := by positivity
  have hq : (0:ℝ) < 1-2/b := sub_pos.mpr ((div_lt_one (by positivity)).mpr h)
  simp [rate,entropy,part,max_eq_left hx,hp.ne',hq.ne']

theorem scale_pos (hb : 2 < b) (ht : 0 < t) (hs : s ≤ t) (hr : 2*t ≤ s*b) :
    0 < scale t b s := by
  by_contra! h
  have hn : scale t b s = 0 := le_antisymm h (scale_nn hb ht hs hr)
  have he := inverse_fraction hb ht hs
  rw [hn,mul_zero,zero_mul] at he
  exact not_lt_of_ge he (by positivity)

theorem base_pos (hb : 2 < b) (ht : 0 < t) (hs : s ≤ t) : 0 < base t b s := by
  unfold base
  split
  · exact one_pos
  exact scale_pos hb ht hs (by omega)

end
end Flagship.Binary.Multiplicity
