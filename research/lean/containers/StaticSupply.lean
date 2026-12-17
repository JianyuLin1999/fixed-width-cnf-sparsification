import RobustTensor

/-!
# A static certificate criterion suffices, only at large cost and tiny vertex price
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


variable {h s m j : ℕ} {X D Z : Finset V} {u : ℝ}

/-- Required only for graphs with every cover costing at least x.
The graph A and the integer h may depend on the graph and on the budget y. -/
def Supply (V : Type*) [DecidableEq V] (r k : ℕ) (q d b x : ℝ) : Prop :=
  ∀ (W : Finset V) (H : Graph V), ranked H W r →
    ∀ y, x ≤ y → 0 < y → Heavy q y H →
    ∃ h : ℕ, 0 < h ∧ y ≤ b*h ∧ Certificate (d*q) H W h k

def rate (d : ℝ) (k : ℕ) : ℝ := 4096*d*k

theorem long_run (hh : 0 < h) (hd : 0 ≤ d) (hq : 0 ≤ q)
    (he : ∀ E ∈ H, E.Nonempty) (hc : Certificate (d*q) H W h k) :
    (k:ℝ)*h ≤ loss (odds (rate d k*q)) H W := by
  have hg := exponential hh (mul_nonneg hd hq) le_rfl he (4*k) hc
  rw [Nat.cast_mul,Nat.cast_ofNat,
    show (4:ℝ)*k*(1024*(d*q)) = rate d k*q by unfold rate;ring] at hg
  refine le_trans ?_ hg
  have hL : 1 ≤ 2*Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith [mul_le_mul_of_nonneg_left hL (show 0 ≤ (k:ℝ)*h by positivity)]

theorem funded (hd : 0 < d) (hb : 0 < b) (hq : 0 < q)
    (h : ∀ m : ℕ, 0 < m → Supply (V × Fin m) r k q d b x)
    (hr : ranked H W r) (hp : 0 < y) (hy : Heavy q y H) :
    rate d k * y ≤ 4096*d*b * loss (odds (rate d k*q)) H W := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max (x/y) 0)
  obtain ⟨hx,hm'⟩ := max_lt_iff.mp hm
  have hm₁ : 0 < m := by exact_mod_cast hm'
  let K : Finset (Fin m) := univ
  have hk : K.card = m := by simp [K]
  have ht := many_heavy hr K hq.le hy
  rw [hk] at ht
  have hM := many_rank hr K
  obtain ⟨h,hh,hu,hc⟩ := h m hm₁ _ _ hM _ ((div_lt_iff₀ hp).mp hx).le (mul_pos hm' hp) ht
  have hw := long_run hh hd.le hq.le (fun E he => (hM E he).1) hc
  have hn : 0 ≤ rate d k * q := by unfold rate; positivity
  rw [many_loss hr K (odds_nonneg hn),hk] at hw
  apply le_of_mul_le_mul_left _ hm'
  calc
    _ = (4096*d*k)*(m*y) := by unfold rate; ring
    _ ≤ (4096*d*k)*(b*h) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = 4096*d*b*(k*h) := by ring
    _ ≤ 4096*d*b*(m*loss (odds (rate d k*q)) H W) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by ring

end
end Flagship.Containers.Routing
