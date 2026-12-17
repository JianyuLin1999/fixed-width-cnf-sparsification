import BirthdayProduct

/-!
# The finite minimization over all deletion sets of a given budget
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}
open Extensions Induced Signal Moments Blocks Links Packing
variable {γ β η θ ρ p R ξ δ : ℝ}
variable {Z σ : ℝ} {l m : ℕ}
variable {e : ℝ} {φ ψ : Point n → ℝ}
open Function
variable {k : ℕ} {v w : Fin n} {f : Fin n → Fin k}


def plays (H : Graph n 2) (m : ℕ) := (layer 2 H).powerset.filter (fun F => F.card ≤ m)

theorem empty_play (H : Graph n 2) (m : ℕ) : ∅ ∈ plays H m := by simp [plays]

def survivor (H : Graph n 2) (j m : ℕ) :=
  (plays H m).inf' ⟨_,empty_play _ _⟩ (fun F =>
    ((avoids (layer j H) F).card:ℝ)/(layer j H).card)

theorem minimizer (H : Graph n 2) (j m : ℕ) :
    ∃ F ⊆ layer 2 H, F.card ≤ m ∧
      survivor H j m = ((avoids (layer j H) F).card:ℝ)/(layer j H).card := by
  obtain ⟨F,hF,he⟩ := exists_mem_eq_inf' (show (plays H m).Nonempty from
    ⟨_,empty_play H m⟩) (fun F => ((avoids (layer j H) F).card:ℝ)/(layer j H).card)
  exact ⟨F,mem_powerset.mp (mem_filter.mp hF).1,(mem_filter.mp hF).2,he⟩

theorem minimizer_le (hf : F ⊆ layer 2 H) (hm : F.card ≤ m) (j : ℕ) :
    survivor H j m ≤ ((avoids (layer j H) F).card:ℝ)/(layer j H).card :=
  inf'_le _ (show F ∈ plays H m from mem_filter.mpr ⟨mem_powerset.mpr hf,hm⟩)

theorem Moon.lower (hu : Moon j δ c H) (hδ : δ ≤ 1/2)
    (hp : available n m ≤ p) (he : p*j ≤ δ) :
    envelope 1 p j - price c (scale 2 n) ≤ survivor H j m := by
  obtain ⟨F,hF,hm,hz⟩ := minimizer H j m
  have hw : edgeRate F ≤ p := by
    refine le_trans ?_ hp
    unfold available edgeRate
    gcongr
  have hq : 0 ≤ edgeRate F := by unfold edgeRate; positivity
  have hf : Uniform F 2 := fun E hE => uniform_layer _ _ _ (hF hE)
  rw [hz,le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hu.1))]
  refine le_trans ?_ (hu.2 F hf ((mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _)).trans he))
  exact mul_le_mul_of_nonneg_right (sub_le_sub (envelope_anti (hq.trans hw) (he.trans hδ) hw)
    le_rfl) (Nat.cast_nonneg _)

theorem Colorable.upper (hv : Colorable j c H) (hne : (layer j H).Nonempty)
    (hk : 0 < k) (hm : (n:ℝ)^2/4/k ≤ m+1) :
    survivor H j m ≤ envelope 1 (1/(k:ℝ)) j + price c (scale 2 n) := by
  obtain ⟨G,hG,hs,he⟩ := hv k m hk hm
  exact (minimizer_le hG hs j).trans ((div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hne))).mpr he)

theorem reciprocal_price (hn : 0 < n) (k m : ℕ) :
    1/(k:ℝ) ≤ available n m ↔ (n:ℝ)^2/4/k ≤ m := by
  rw [available,le_div_iff₀ (by positivity),div_right_comm,div_le_iff₀ (by norm_num : (0:ℝ)<4)]
  rw [one_div_mul_eq_div,mul_comm _ (4:ℝ)]

end
end Typical.Survival
