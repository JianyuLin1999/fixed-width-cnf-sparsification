import PinTest
import PivotMean

/-!
# The required sample size counts only vertices off the patch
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

namespace Pin
variable {Z X Y : Finset (Fin n)} {A₀ B₀ : Finset (Fin m)} {K L M c : ℕ} {Λ Γ : Finset (Host n)} {G₀ : Host n} {e : Fin n → Fin m}

def request (Z : Finset (Fin n)) (D : ℕ) (C : Host n) :=
  (loose C Z).card - (freeParts C Z + 2*C.card/D)

theorem request_upper (hn : C.Nonempty) (hc : C ⊆ pairs n)
    (D : ℕ) (Z : Finset (Fin n)) :
    freeParts C Z + request Z D C ≤ (loose C Z).card := by
  have hh : freeParts C Z ≤ (loose C Z).card := (budget hn hc Z).bound
  exact (Nat.add_le_add_left (Nat.sub_le_sub_left
    (Nat.le_add_right (freeParts C Z) (2*C.card/D)) _) _).trans_eq (Nat.add_sub_of_le hh)

theorem request_sample (hd : 0 < D) (he : allows Z D U C) :
    request Z D C ≤ (loose C Z ∩ U).card := by
  have hz : (loose C Z \ U).card - freeParts C Z ≤ 2*C.card/D := by
    rw [Nat.le_div_iff_mul_le hd,mul_comm,Nat.mul_sub]
    unfold allows at he
    omega
  have h := card_sdiff_add_card_inter (loose C Z) U
  unfold request
  omega

theorem request_lower (hd : 0 < D) (he : 2 ≤ (D:ℝ)*η)
    (hn : C.Nonempty) (hc : C ⊆ pairs n) (ho : locked C Z (α+4*η)) :
    (α+3*η)*C.card ≤ (request Z D C:ℝ) := by
  have h : (α+4*η)*C.card + freeParts C Z ≤ (loose C Z).card := (budget hn hc Z).density _ ho
  have h₁ : ((2*C.card/D:ℕ) : ℝ) ≤ η * C.card := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hd : (0:ℝ) < D)
    have h₂ : ((2*C.card/D:ℕ) : ℝ) * D ≤ 2 * (C.card:ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (2*C.card) D
    linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) C.card)]
  have h₂ : ((loose C Z).card:ℝ) ≤ (request Z D C:ℝ) +
      (freeParts C Z:ℝ) + ((2*C.card/D:ℕ):ℝ) := by
    exact_mod_cast (show (loose C Z).card ≤ request Z D C + freeParts C Z + 2*C.card/D by
      unfold request; omega)
  linarith

theorem frequency (hn : 0 < n) (hs : s ≤ r) (hd : 0 < D)
    (Z : Finset (Fin n)) (C : Host n) :
    (((layer n s).filter (fun U => allows Z D U C)).card:ℝ) ≤
      (2:ℝ)^(loose C Z).card * ((layer n s).card * ((r:ℝ)/n)^request Z D C) := by
  let I := powersetCard (request Z D C) (loose C Z)
  have ha : (layer n s).filter (fun U => allows Z D U C) ⊆ I.biUnion (above s) := by
    intro U hu
    obtain ⟨hU,he⟩ := mem_filter.mp hu
    obtain ⟨T,ht⟩ := powersetCard_nonempty.mpr (request_sample hd he)
    obtain ⟨ht₁,ht₂⟩ := mem_powersetCard.mp ht
    exact mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨ht₁.trans inter_subset_left,ht₂⟩,
      mem_filter.mpr ⟨hU,ht₁.trans inter_subset_right⟩⟩
  have hx : (((layer n s).filter (fun U => allows Z D U C)).card:ℝ) ≤
      ∑ T ∈ I, ((above s T).card:ℝ) := by
    exact_mod_cast (card_le_card ha).trans card_biUnion_le
  have hh (T) (ht : T ∈ I) : ((above s T).card:ℝ) ≤
      (layer n s).card * ((r:ℝ)/n)^request Z D C := by
    rw [←(mem_powersetCard.mp ht).2]
    exact sample_le hn hs T
  refine (hx.trans (sum_le_sum hh)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  unfold I
  rw [card_powersetCard]
  exact_mod_cast Nat.choose_le_two_pow ..

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
