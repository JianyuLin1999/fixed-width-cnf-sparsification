import StarWeights

/-!
# Conditional loss and the weight of false positives
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
open Robust.Design
variable {l : ℕ}


def loss (k d : ℕ) := (floorMass k)^d/(d:ℝ)

theorem floorMass_bounds (hk : 0 < k) : 0 < floorMass k ∧ floorMass k ≤ 1 := by
  unfold floorMass
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  exact ⟨by positivity,one_div_le_one_div_of_le zero_lt_one
    (one_le_mul_of_one_le_of_one_le h (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))) |>.trans
      (by norm_num)⟩

theorem loss_pos (hk : 0 < k) (hd : 0 < d) : 0 < loss k d := by
  have h := (floorMass_bounds hk).1
  unfold loss
  positivity

theorem loss_good (hd : 0 < d) :
    1 - (floorMass k)^d ≤ Real.exp (-(loss k d))^d := by
  have he : (d:ℝ)* -(loss k d) = -(floorMass k)^d := by
    unfold loss
    have hh : 0 < (d:ℝ) := by exact_mod_cast hd
    field_simp
  rw [← Real.exp_nat_mul,he]
  linarith only [Real.add_one_le_exp (-(floorMass k)^d)]

variable [Fintype I]

abbrev Masks (I : Type) (k : ℕ) := I → Finset (Fin k)

def proper (u : Masks I k) := ∀ i, u i ≠ univ

def frozen (A : Finset I) (u : Masks I k) := ∀ i ∉ A, u i ≠ univ

variable [DecidableEq I]

def correct (g : ℕ) (F : Masks I k → Finset V) (W : Finset (Finset V)) :=
  ∑ u ∈ univ.filter (fun u => F u ∈ W ∧ proper u), wt (legal g) u

def incorrect (g : ℕ) (A : Finset I) (F : Masks I k → Finset V) (W : Finset (Finset V)) :=
  ∑ u ∈ univ.filter (fun u => F u ∈ W ∧ frozen A u), wt (pay g) u

variable {R T : Finset V} {A : Finset I} {f : I → Finset V}
    {F : Masks I k → Finset V} {S W Z : Finset (Finset V)}

theorem correct_le (hk : 0 < k) (g : ℕ) (F : Masks I k → Finset V) (W : Finset (Finset V)) :
    correct g F W ≤ 1 := by
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun u _ _ => wt_nonneg (legal_nn g) u)).trans_eq (norm_slots (legal_total hk g))

theorem incorrect_nn (g : ℕ) (A : Finset I) (F : Masks I k → Finset V) (W : Finset (Finset V)) :
    0 ≤ incorrect g A F W := sum_nonneg fun u _ => wt_nonneg (pay_nn g) u

def FullFails (A : Finset I) (F : Masks I k → Finset V) (Z : Finset (Finset V)) :=
  ∀ u i, i ∈ A → u i = univ → F u ∉ Z

theorem star_estimate
    (hk : 2 ≤ k) (hg : 1 ≤ g) (hd : 0 < d) {a : ℝ} (ha : 1 ≤ a)
    (hp : a ≤ g*floorMass k)
    (h : Display R T A f F) (hn : FullFails A F Z) (hw : Controlled S W)
    (hs : Works (footprint R S) T A f d r) :
    correct g F W ≤ Real.exp (-(loss k d))^r + incorrect g A F (W \ Z)/a^r := by
  obtain ⟨G,hG,hg',hc⟩ := hs
  have h₀ : 0 < k := by omega
  have h₁ := floorMass_bounds h₀
  have h₂ := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (loss_pos h₀ hd).le)
  refine le_trans ?_ (add_le_add_left (pow_le_pow_of_le_one (Real.exp_pos _).le h₂
    (show r ≤ G.card - r by omega)) _)
  unfold correct incorrect
  refine partial_bound _ _ _ _ _ _ univ hd (two_letters hk) (legal_nn g) (legal_total h₀ g)
    (legal_le g) ha (hp.trans (full_value h₀ hg)) h₁.1.le h₁.2 (min_legal h₀ hg)
    (Real.exp_pos _).le h₂ (loss_good hd) ?_
  intro s hs u hr hu
  have hh := h.star hw (fun w hw => (mem_filter.mp hw).2.1) hc hG hs hu
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < s.card)
  refine mem_filter.mpr ⟨mem_univ _,mem_sdiff.mpr ⟨hh,hn _ i (hG (hs hi))
    (by simp [stars,hi])⟩,?_⟩
  obtain ⟨w,hw',hf⟩ := shatter_witness hu
  intro j hj
  have hx : j ∉ s := fun he => hj (hG (hs he))
  simpa only [stars,if_neg hx,← hf j hx] using (mem_filter.mp hw').2.2 j

end
end Robust.Explicit
