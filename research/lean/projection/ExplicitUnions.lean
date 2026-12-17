import ExplicitAtScale

/-!
# One hard input against all unions of signed clauses with a common witness budget
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
open Robust.Design
variable {l : ℕ}

open Robust.Cube

open Robust.Scale Filter
variable {β δ s C α : ℝ} {t n M : ℕ}


open Typical Flagship.Projected
variable {H : Graph n k} {τ π b : ℝ}

def Direct (H : Graph n k) (s b : ℝ) :=
  ∀ (Y : Type) (J : Finset Y) (F : Y → CNF (Fin n)) (δ : ℝ),
    (J.card:ℝ) ≤ Real.exp s → δ < 1-(n:ℝ)⁻¹ →
    (distance (J.biUnion fun i => models (F i)) (Typical.solutions (edges n k) H):ℝ) ≤
      δ * (Typical.solutions (edges n k) H).card →
    ∃ i ∈ J, expense k n s b < ((supports (F i)).card:ℝ)

def WithWitness (H : Graph n k) (s b : ℝ) :=
  ∀ (Y : Type) (A : Y → Type) [∀ i, Fintype (A i)] (J : Finset Y)
    (F : (i : Y) → CNF (Fin n ⊕ A i)) (δ : ℝ),
    (witnesses J A:ℝ) ≤ Real.exp s → δ < 1-(n:ℝ)⁻¹ →
    (distance (J.biUnion fun i => project (F i)) (Typical.solutions (edges n k) H):ℝ) ≤
      δ * (Typical.solutions (edges n k) H).card →
    ∃ i ∈ J, expense k n s b < ((exposed (F i)).card:ℝ)

theorem HardHost.paid (h : HardHost H s b τ π) (hn : 0 < n)
    (hm : (M:ℝ) ≤ Real.exp s) (hd : δ < 1-(n:ℝ)⁻¹) :
    2*M*τ < 1-δ ∧ 2*M*π ≤ 1 := by
  obtain ⟨hp,hπ,hτ⟩ := h.rates
  have he := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)) (hp.le.trans hπ)).trans hτ
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨by linarith only [he,hd],(mul_le_mul_of_nonneg_left hπ (by positivity)).trans
    (he.trans (inv_le_one_of_one_le₀ hn'))⟩

theorem HardHost.pressure (h : HardHost H s b τ π) (hk : 0 < k) (hn : 0 < n) :
    Direct H s b ∧ WithWitness H s b := by
  obtain ⟨hp,hπ,_⟩ := h.rates
  constructor
  · intro Y J F δ hm hd he
    obtain ⟨h₁,h₂⟩ := h.paid hn hm hd
    exact signed_cost (hp.le.trans hπ) hp.le (empty_clique hk H) h.lower J F h₁ h₂ he
  intro Y A _ J F δ hm hd he
  obtain ⟨h₁,h₂⟩ := h.paid hn hm hd
  exact projected_cost (A:=A) (hp.le.trans hπ) hp.le (empty_clique hk H) h.lower J F h₁ h₂ he

theorem all_widths (hk : 2 ≤ k) :
    ∃ c b : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0 ≤ s → s ≤ c*n →
      ∃ H : Graph n k, Occurs H ∧ Direct H s b ∧ WithWitness H s b := by
  obtain ⟨c,b,hc,hc',hb,hh⟩ := scaled_input hk
  refine ⟨c,b,hc,hc',hb,?_⟩
  filter_upwards [hh,eventually_gt_atTop 0] with n h hn
  intro s hs he
  obtain ⟨t,w,m,f,_,_,_,hp⟩ := h s hs he
  exact ⟨host k t w f,hp.occurs,hp.pressure (by omega) hn⟩

end
end Robust.Explicit
