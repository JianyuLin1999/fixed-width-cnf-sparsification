import RankPairs

/-!
# Uniform area for single anchors and reversed pairs
-/
namespace Typical.Ranks
open Finset Extensions Signal Induced Blocks Packing Filter Links Face Trials Tables FirstWindow
open scoped Classical Topology
noncomputable section
variable {n : ℕ} {v w : Fin n} {x y b h d : ℝ} {H : Graph n 2}

def permit (d : ℝ) (n : ℕ) := ⌊d*(n:ℝ)^2/2⌋₊

theorem low_rank (hx : 1/2 ≤ x) (hn : 4 ≤ n)
    (hv : maskSize x n ≤ v.val) : n ≤ 4*v.val := by
  have hl : x*n < (v.val:ℝ)+1 := (Nat.lt_floor_add_one _).trans_le
    (add_le_add (Nat.cast_le.mpr hv) le_rfl)
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h : (n:ℝ) ≤ 4*v.val := by
    linarith only [hn',hl,mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg n)]
  exact_mod_cast h

theorem charge_single (hh : 0 ≤ h) (hg : Good h n H)
    (hv : n ≤ 4*v.val) (hd : 1/4 ≤ d) :
    (labels 2 (block H v v)).card ≤ permit (d+4*h) n := by
  apply Nat.le_floor
  apply (single_bound hg hv).trans
  have hu := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) v.val) (Nat.cast_le.mpr v.isLt.le) 2
  linarith only [hu,mul_le_mul_of_nonneg_left hu hh,
    mul_le_mul_of_nonneg_right hd (sq_nonneg (n:ℝ)),mul_nonneg hh (sq_nonneg (n:ℝ))]

theorem charge_pair (hh : 0 ≤ h) (hg : Good h n H) (hv : n ≤ 4*v.val) (hle : v < w)
    (hx : 0 < x) (h₁ : maskSize x n ≤ v.val) (h₂ : w.val < maskSize (last b x) n)
    (he : v.val+w.val+1 = maskSize x n + maskSize (last b x) n) :
    (labels 2 (block H v w)).card ≤ permit (cap b*x^2+4*h) n := by
  have hn : 0 < n := by omega
  have hx' : x < last b x := by
    by_contra! h
    have hu : maskSize (last b x) n ≤ maskSize x n :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
    omega
  have hu : x*n ≤ (v.val:ℝ)+1 := (Nat.lt_floor_add_one _).le.trans
    (add_le_add (Nat.cast_le.mpr h₁) le_rfl)
  have ha : (v.val:ℝ)+1 ≤ (w.val:ℝ) := by exact_mod_cast (show v.val+1 ≤ w.val by omega)
  have hs : (w.val:ℝ)+((v.val:ℝ)+1) ≤ last b x*n+x*n := by
    have he' := congrArg (fun i : ℕ => (i:ℝ)) he
    push_cast at he'
    have hm : (maskSize x n:ℝ) ≤ x*n := Nat.floor_le (by positivity)
    have ht : (maskSize (last b x) n:ℝ) ≤ last b x*n :=
      Nat.floor_le (mul_nonneg (hx.trans hx').le (Nat.cast_nonneg _))
    linarith only [he',hm,ht]
  have hf := extreme (by positivity) hu ha hs
  have hp := mul_le_mul_of_nonneg_right (pair_budget hx' hx) (sq_nonneg (n:ℝ))
  apply Nat.le_floor
  apply (paired_bound hh hg hv hle).trans
  linarith only [hf,hp,Nat.cast_nonneg (α:=ℝ) v.val]

theorem charge_lineup (hh : 0 ≤ h) (hg : Good h n H) (hn : 4 ≤ n)
    (hx : 1/2 ≤ x) (hx' : x ≤ 1) (hd : 1/4 ≤ cap b*x^2)
    (hp : (v,w) ∈ lineup n (maskSize x n) (maskSize (last b x) n)) :
    (labels 2 (block H v w)).card ≤ permit (cap b*x^2+4*h) n := by
  have hx₀ : 0 < x := by linarith
  rcases (mem_filter.mp hp).2 with ⟨h₁,hl,h₂,he⟩|⟨h₁,e⟩
  · have hv := low_rank hx hn (v:=v) h₁
    change v ≤ w at hl
    rcases hl.eq_or_lt with rfl|hl
    · exact charge_single hh hg hv hd
    exact charge_pair hh hg hv hl hx₀ h₁ h₂ he
  change v = w at e
  subst w
  exact charge_single hh hg (low_rank (hx.trans (last_ge b hx₀.le hx')) hn h₁) hd

end
end Typical.Ranks
