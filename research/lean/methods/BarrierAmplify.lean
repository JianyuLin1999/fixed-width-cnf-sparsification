import BarrierJoin

/-!
# High probability of a charge above the singleton bound
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}
variable {i₀ j₀ e₀ : ℕ} {f g h₀ : Finset V → ℝ} {x₀ y₀ A₀ B₀ D₀ L₀ v₀ : ℝ}

theorem Regime.many (g : Regime k s n a t p q b z R) (hj : 1 ≤ j) :
    ∃ (H : Graph ℕ) (W : Finset ℕ), Witness H W k s (j*n) a t p q R (j*(inverse k s z)⁻¹) := by
  induction j,hj using Nat.le_induction with
  | base =>
    obtain ⟨H,W,_,h⟩ := g.fresh ∅
    exact ⟨H,W,by simpa using h⟩
  | succ j _ ih =>
    obtain ⟨H,W,h⟩ := ih
    obtain ⟨G,D,hd,h'⟩ := g.fresh W
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    have ht : 0 ≤ t := by linarith [g.ht,g.hp]
    exact ⟨_,_,Witness.merge hd ht (g.hq.trans_le g.ha).le g.hp.le g.unit g.hq.le h h'⟩

def copies (k s : ℕ) (z c : ℝ) := ⌈c*inverse k s z⌉₊

theorem copies_bound (hc : 1 ≤ c) (hz : 1 ≤ z) (k s : ℕ) :
    1 ≤ copies k s z c ∧ c ≤ (copies k s z c:ℝ)*(inverse k s z)⁻¹ ∧
    (copies k s z c:ℝ) ≤ (c+1)*inverse k s z := by
  have hh := inverse_big k s hz
  have hp : 0 < inverse k s z := by linarith
  have ht : 1 ≤ c*inverse k s z := one_le_mul_of_one_le_of_one_le hc hh
  have h₁ : c*inverse k s z ≤ (copies k s z c:ℝ) := Nat.le_ceil _
  have h₂ : (copies k s z c:ℝ) < c*inverse k s z+1 :=
    Nat.ceil_lt_add_one (by linarith)
  exact ⟨by exact_mod_cast ht.trans h₁, by rw [←div_eq_mul_inv,le_div_iff₀ hp];exact h₁,
    by linarith⟩

theorem enough_copies (hc : 1 ≤ c) (hz : 64 ≤ z) (hs : s+2 ≤ k)
    (hb : 0 < b) (hq : 0 < q) (ha : q ≤ a) (hn : a*n = z^2*k)
    (hgap : (c+1)*(8192*b)^k ≤ z^(k-1-s)) :
    q*(2*(copies k s z c*n:ℕ):ℝ) ≤ (z^2/(2*b))^k := by
  have hz' : 1 ≤ z := by linarith
  have hz₀ : 0 < z := by linarith
  have hx : (2:ℝ)*k ≤ 2^k := by
    have hk : 2 ≤ k := by omega
    clear * - k hk
    induction k,hk using Nat.le_induction with
    | base => norm_num
    | succ k h ih => rw [Nat.cast_succ,pow_succ];linarith [show (2:ℝ) ≤ k by exact_mod_cast h]
  have hy : q*(2*n) ≤ 2^k*z^2 := by
    linarith [mul_le_mul_of_nonneg_right hx (sq_nonneg z),
      mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) n)]
  push_cast
  calc
    _ = (copies k s z c:ℝ) * (q*(2*n)) := by ring
    _ ≤ (c+1)*inverse k s z*(2^k*z^2) :=
      mul_le_mul (copies_bound hc hz' k s).2.2 hy (by positivity)
        (by have := inverse_big k s hz';positivity)
    _ ≤ _ := by
      rw [div_pow,le_div_iff₀ (by positivity)]
      have he : 2*k = k-1-s+(2*s+(k-1-s))+2 := by omega
      calc
        _ = (c+1)*(8192*b)^k * z^(2*s+(k-1-s)) * z^2 := by
          rw [inverse,show 8192*b = 2048*2*(2*b) by ring,mul_pow ((2048:ℝ)*2) (2*b),mul_pow (2048:ℝ) 2];ring
        _ ≤ z^(k-1-s)*z^(2*s+(k-1-s))*z^2 := by gcongr
        _ = _ := by rw [←pow_add,←pow_add,←he,pow_mul]

end
end Flagship.Containers.Routing.RatioBound.Barrier
