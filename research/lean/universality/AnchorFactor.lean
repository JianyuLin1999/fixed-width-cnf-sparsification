import AnchorTicket

/-!
# Exponential room for both local constraints
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

variable {K L M c : ℕ} {X Y Z : Finset (Fin n)} {e e' : Fin n → Fin n}
variable {R Q : Finset (Fin n → Fin n)} {o v' r' t' : Fin n}

variable {ν : Fin n → Fin m} {ι : Fin m → Fin n} {u₀ : Fin m}
variable {Λ Γ : Finset (Host n)} {I : Finset (Ticket n m)}

def growthBase (Δ : ℕ) : ℝ := 2*(2*(Δ:ℝ)+1)^2
def anchorMargin (Δ : ℕ) : ℝ := 32 * 4 * growthBase Δ * (32*(2*(Δ:ℝ)+1))^2
def rateCost (q : ℝ) (C : Host n) : ℝ := (q/4)^C.card
def payAt (q : ℝ) (Δ : ℕ) (C : Host n) : ℝ := rateCost q C / (32*growthBase Δ^C.card)

theorem growthBase_ge (Δ : ℕ) : 1 ≤ growthBase Δ := by unfold growthBase;nlinarith [Nat.cast_nonneg (α:=ℝ) Δ]
theorem rateCost_nn (hq : 0 ≤ q) (C : Host n) : 0 ≤ rateCost q C := by unfold rateCost;positivity

theorem payAt_nn (hq : 0 ≤ q) (Δ : ℕ) (C : Host n) : 0 ≤ payAt q Δ C := by
  have := growthBase_ge Δ
  exact div_nonneg (rateCost_nn hq C) (mul_nonneg (by norm_num)
    (pow_nonneg (by linarith) _))

theorem payAt_le (hq : 0 ≤ q) (Δ : ℕ) (C : Host n) : payAt q Δ C ≤ rateCost q C / 32 :=
  div_le_div_of_nonneg_left (rateCost_nn hq C) (by norm_num)
    (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (growthBase_ge Δ)))

theorem cap_rate (hm : 0 < m) (hn : n ≤ 2*m) (hp : 0 < p) (hu : 1 ≤ ω)
    (hΔ : anchorMargin Δ ≤ ω) (hc : C ⊆ pairs n) (he : C.Nonempty) (W : Finset (Fin n)) :
    ((vertices C).card+1:ℝ) * capAt Δ W C ω p * fee m (vertices C \ W).card ≤
      payAt (p/ω^6) Δ C := by
  let v := (vertices C).card
  let k := (vertices C \ W).card
  let b : ℝ := 2*Δ+1
  have h₀ : 0 < ω := by linarith
  have h₁ : 0 < (m:ℝ) := by positivity
  have h₂ : 0 ≤ b := by unfold b;positivity
  have h₃ : 1 ≤ 32*b := by unfold b;linarith [Nat.cast_nonneg (α:=ℝ) Δ]
  have h₄ : k ≤ v := card_le_card sdiff_subset
  have h₅ : (v:ℝ)+1 ≤ 2^v := by exact_mod_cast Nat.lt_two_pow_self (n:=v)
  have h₆ : (n:ℝ)*(8/m) ≤ 16 := by
    rw [←mul_div_assoc,div_le_iff₀ h₁]
    linarith [show (n:ℝ) ≤ 2*m by exact_mod_cast hn]
  have ha : (v+1:ℝ)*b^v*((n:ℝ)*(8/m))^k ≤ ((32*b)^2)^C.card := by
    have h₇ := (pow_le_pow_left₀ (by positivity) h₆ k).trans
      (pow_le_pow_right₀ (by norm_num) h₄)
    refine (mul_le_mul (mul_le_mul_of_nonneg_right h₅ (pow_nonneg h₂ _)) h₇
      (by positivity) (by positivity)).trans ?_
    rw [←mul_pow,←mul_pow,show (2:ℝ)*b*16=32*b by ring,←pow_mul]
    exact pow_le_pow_right₀ h₃ (vertex_bound hc)
  have hb : ((vertices C).card+1:ℝ) * capAt Δ W C ω p * fee m k ≤
      ((32*b)^2*(p/ω^7))^C.card := by
    rw [mul_pow ((32*b)^2)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (p/ω^7)^C.card))
    change (v+1:ℝ)*(b^v*((n:ℝ)^k*(p/ω^7)^C.card))*(8/(m:ℝ))^k ≤ _
    rw [mul_pow]
    exact le_of_eq (by ring)
  have hg : 0 < growthBase Δ := lt_of_lt_of_le (by norm_num) (growthBase_ge Δ)
  refine hb.trans ?_
  unfold payAt rateCost
  rw [le_div_iff₀ (by positivity)]
  have he' : (32:ℝ) ≤ 32^C.card := le_self_pow₀ (by norm_num) (card_pos.mpr he).ne'
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he' (pow_nonneg hg.le _))
    (by positivity : 0 ≤ ((32*b)^2*(p/ω^7))^C.card)).trans ?_
  rw [←mul_pow,←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  field_simp
  unfold anchorMargin at hΔ
  dsimp [b]
  linarith

end
end Flagship.Containers.Routing.Universality.Pivot
