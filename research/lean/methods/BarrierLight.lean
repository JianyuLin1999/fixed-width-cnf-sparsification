import BarrierLocal

/-!
# Small global charges require small charges in both parts
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}
variable {i₀ j₀ e₀ : ℕ} {f g h₀ : Finset V → ℝ} {x₀ y₀ A₀ B₀ D₀ L₀ v₀ : ℝ}

def raw (H : Graph V) (W X : Finset V) (t p q : ℝ) (s : ℕ) :=
  bill q (remain H (low H W X t p s) X)

def quiet (H : Graph V) (W X : Finset V) (t p q : ℝ) (s : ℕ) (R : ℝ) :=
  if raw H W X t p q s < R then score H W t p X else 0

def light (H : Graph V) (W : Finset V) (a t p q : ℝ) (s : ℕ) (R : ℝ) :=
  law W a (fun X => quiet H W X t p q s R)

def norm (H : Graph V) (W : Finset V) (a t p : ℝ) :=
  law W a (score H W t p)

theorem raw_le (hd : Disjoint W D) (hh : Stored H W) (hg : Stored G D)
    (hx : X ⊆ W) (hy : Y ⊆ D) (ht : 0 ≤ t) (hp : 0 ≤ p) (hq : 0 ≤ q) (s : ℕ) :
    raw H W X t p q s ≤ raw (H ∪ G) (W ∪ D) (X ∪ Y) t p q s := by
  rw [raw,raw,bill_sum,bill_sum]
  exact sum_le_sum_of_subset_of_nonneg (keeps_remain hd hh hg hx hy ht hp s)
    (fun _ _ _ => by positivity)

theorem quiet_nn (ht : 0 ≤ t) (hp : 0 ≤ p) (H : Graph V) (W X : Finset V)
    (q : ℝ) (s : ℕ) (R : ℝ) : 0 ≤ quiet H W X t p q s R := by
  unfold quiet
  split
  · exact val_nn ht (by positivity) ..
  · exact le_rfl

theorem light_le (hd : Disjoint W D) (hh : Stored H W) (hg : Stored G D)
    (ht : 0 ≤ t) (hp : 0 ≤ p) (ha : 0 ≤ a) (hq : 0 ≤ q) (s : ℕ) (R : ℝ) :
    light (H ∪ G) (W ∪ D) a t p q s R ≤ light H W a t p q s R * light G D a t p q s R := by
  unfold light
  rw [joint hd,←law_right]
  apply law_mono ha
  intro X hx
  rw [←law_left]
  apply law_mono ha
  intro Y hy
  unfold quiet
  split
  next hc =>
    have h₁ := (raw_le hd hh hg hx hy ht hp hq s).trans_lt hc
    have h₂ := raw_le hd.symm hg hh hy hx ht hp hq s
    rw [union_comm G,union_comm D,union_comm Y] at h₂
    rw [if_pos h₁,if_pos (h₂.trans_lt hc),product_score hd hh hg hx hy ht hp]
  · exact mul_nonneg (quiet_nn ht hp ..) (quiet_nn ht hp ..)

theorem norm_eq (hd : Disjoint W D) (hh : Stored H W) (hg : Stored G D)
    (ht : 0 ≤ t) (hp : 0 ≤ p) (a : ℝ) :
    norm (H ∪ G) (W ∪ D) a t p = norm H W a t p * norm G D a t p := by
  exact independent hd a (fun _ hx _ hy => product_score hd hh hg hx hy ht hp)

end
end Flagship.Containers.Routing.RatioBound.Barrier
