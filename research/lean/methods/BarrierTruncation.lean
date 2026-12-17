import BarrierHigh

/-!
# Even a cap at the price of a cheapest cover fails
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}
variable {i₀ j₀ e₀ : ℕ} {f g h₀ : Finset V → ℝ} {x₀ y₀ A₀ B₀ D₀ L₀ v₀ : ℝ}

theorem debt_expected (hp : 0 < p) (ht : 0 ≤ t) (ht' : t ≤ p) (ha : 0 ≤ a)
    (hq : 0 < q) (H : Graph V) (W : Finset V) :
    (q/p)*law W a (fun X => score H W t p X * debt H W t p X) ≤
      3/4*(q*W.card)*norm H W a t p := by
  have h₁ : 3/4*(q*W.card) = (q/p)*(3/4*W.card*p) := by field_simp
  rw [h₁,mul_assoc,norm,←law_left W a (3/4*W.card*p)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply law_mono ha
  intro X _
  rw [mul_comm (score ..)]
  exact mul_le_mul_of_nonneg_right (three_quarters hp.le ht' H W X) (val_nn ht (by positivity) ..)

theorem Witness.strict (g : Witness H W k s n a t p q R x)
    (hx : 16 ≤ x) (hr : q*W.card ≤ R) (hn : 0 < n)
    (hp : 0 < p) (ht : 0 ≤ t) (ht' : t ≤ p) (ha : 0 ≤ a) (hq : 0 < q)
    (hM : 2*q*W.card ≤ M) (hg : Covers G H) :
    (q/p)*law W a (fun X => score H W t p X * debt H W t p X) <
      law W a (fun X => score H W t p X * min (bill q G) (charge H W X t p M q s)) := by
  apply lt_of_le_of_lt (debt_expected hp ht ht' ha hq H W)
  apply lt_of_lt_of_le _ (g.truncated hx hr hp ht ht' ha hq hM (g.heavy G hg))
  have hw : 0 < W.card := hn.trans_le g.small
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by norm_num) (by positivity)) g.pos

theorem large_parameters (hs : s+2 ≤ k) (hq : 0 < q) (ha : q ≤ a)
    (m : ℕ) :
    ∃ (n : ℕ) (z : ℝ), m < n ∧ 64 ≤ z ∧ a*n = z^2*k ∧ 16*k ≤ q*n ∧
      (c+1)*(8192*(a/q))^k ≤ z^(k-1-s) := by
  have h₀ := hq.trans_le ha
  let A := max 64 ((c+1)*(8192*(a/q))^k)
  obtain ⟨n,hn⟩ := exists_nat_gt (max (m:ℝ) (max (16*k/q) (A^2*k/a)))
  have hm : m < n := by exact_mod_cast (max_lt_iff.mp hn).1
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp (max_lt_iff.mp hn).2
  have hk : (0:ℝ)<k := by exact_mod_cast (show 0 < k by omega)
  let z := Real.sqrt (a*n/k)
  have he : z^2 = a*n/k := Real.sq_sqrt (by positivity)
  have hz : A ≤ z := by
    have hl := (div_lt_iff₀ h₀).mp h₂
    have hz' : A^2 < a*n/k := (lt_div_iff₀ hk).mpr (by linarith)
    nlinarith [show 0 ≤ z from Real.sqrt_nonneg _]
  have hh := (le_max_left _ _).trans hz
  exact ⟨n,z,hm,hh,by rw [he,div_mul_cancel₀ _ hk.ne'],
    by linarith [(div_lt_iff₀ hq).mp h₁],((le_max_right _ _).trans hz).trans
      (le_self_pow₀ (by linarith) (by omega))⟩

end
end Flagship.Containers.Routing.RatioBound.Barrier
