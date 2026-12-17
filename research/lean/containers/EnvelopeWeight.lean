import EnvelopePart

/-!
# Comparing weights of a pair and its encoding
-/
namespace Flagship.Containers.Routing.Envelope
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R d₀ : ℝ} {m k n r i h s l j d : ℕ} {v : V}

def weight (H : Graph V) (W : Finset V) (a t p : ℝ) (X : Finset V) :=
  odds a^X.card * score H W t p X

theorem weight_nn (ha : 0 ≤ a) (ht : 0 ≤ t) (hp : 0 < p)
    (H : Graph V) (W X : Finset V) :
    0 ≤ weight H W a t p X :=
  mul_nonneg (pow_nonneg (odds_nonneg ha) _) (val_nn ht (by positivity) _ _ _)

def window (H : Graph V) (W : Finset V) (t p z : ℝ) : Graph V :=
  (inputs H W).filter fun X => debt H W t p X ≤ z

def book (H : Graph V) (W Y : Finset V) (t p : ℝ) (m : ℕ) :=
  (labels (labelsAt H W Y t p) m).sigma fun T => (found H (Y ∪ T)).powerset

theorem paid (hp : 0 < p) (ht : 0 ≤ t) (hq : 0 ≤ q) (ha : 262144*q ≤ a)
    (hk : k ≤ 2*U.card) (hu : U ⊆ F) (hd : Disjoint X U)
    (hv : (1/16:ℝ)^U.card * score H W t p X ≤ score H W t p (X ∪ U)) :
    weight H W a t p X * q^F.card ≤
      weight H W a t p (X ∪ U) * ((1/128:ℝ)^k * q^(F \ U).card) := by
  have ha' := odds_nonneg (by linarith : 0 ≤ a)
  have hv' : 0 ≤ score H W t p X := val_nn ht (by positivity) _ _ _
  have hx : q^U.card ≤ (odds a * (1/16:ℝ))^U.card * (1/128:ℝ)^k := by
    calc
      _ ≤ ((odds a*(1/16:ℝ))*((1/128:ℝ)^2))^U.card :=
        pow_le_pow_left₀ hq (by unfold odds;linarith [Real.add_one_le_exp a]) _
      _ ≤ _ := by
        rw [mul_pow,←pow_mul]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk) (by positivity)
  have hf : F.card = U.card + (F \ U).card := by
    rw [card_sdiff_of_subset hu]; have := card_le_card hu;omega
  rw [weight,weight,hf,pow_add,card_union_of_disjoint hd,pow_add]
  calc
    _ ≤ odds a^X.card * score H W t p X *
        (((odds a*(1/16:ℝ))^U.card * (1/128:ℝ)^k) * q^(F \ U).card) := by gcongr
    _ = odds a^X.card * odds a^U.card * ((1/16:ℝ)^U.card * score H W t p X)
        * ((1/128:ℝ)^k*q^(F \ U).card) := by rw [mul_pow];ring
    _ ≤ _ := by gcongr

end
end Flagship.Containers.Routing.Envelope
