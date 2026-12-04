import KReady
import KPrefix

/-! End-to-end single-output lower bound on actual Boolean assignments.
The same finite block works simultaneously for every number of copies and
every sound signed output of the stipulated width and total clause budget. -/
namespace ExactWidth.Hard
open Finset Filter Phase3.StandardModel Phase9.LocalBarrier Phase9.MainBound
open FixedWidthKernel.Scale
open scoped Classical

def BlockHard (k u : ℕ) : Prop :=
  ∃ R H : Finset (Finset (V k u)),
    R ⊆ level (k*u) ∧ R.Nonempty ∧ (k-1)*draws k u ≤ k*R.card ∧ R.card ≤ draws k u ∧
    (∀ e∈H,e.card=k) ∧ (∀ v, ∃ e∈H,v∈e) ∧ (∀ Z∈R,∀ e∈H,¬e⊆Z) ∧
    (height k u).choose k ≤ 2*H.card ∧
    ∀ t : ℕ, (∀ z∈Prefix.assignments t R, models (input t H) z) ∧
    (∀ G : Formula (Fin t × V k u), G.card ≤ t*height k u*budget k u →
       (∀ c∈G,c.card≤k) → (∀ z,models G z → models (input t H) z) →
       (((Prefix.assignments t R).filter (models G)).card:ℝ) ≤
          ((Prefix.assignments t R).card:ℝ)*(fraction k u)^((t:ℝ)/(24*k))) ∧
    (∀ m (Gs : Fin m → Formula (Fin t × V k u)),
      (∀ a,(Gs a).card ≤ t*height k u*budget k u) → (∀ a,∀ c∈Gs a,c.card≤k) →
      (∀ z,models (input t H) z ↔ ∃ a,models (Gs a) z) →
      1 ≤ (m:ℝ)*(fraction k u)^((t:ℝ)/(24*k)))

theorem eventually_hard (k : ℕ) (hk : 2≤k) : ∀ᶠ u : ℕ in atTop, BlockHard k u := by
  classical
  filter_upwards [eventually_ready k hk,eventually_ge_atTop k] with u ready hu
  obtain ⟨R,H,layer,non,lo,hi,edge,vis,safe,dense,sample⟩ := ready
  refine ⟨R,H,layer,non,lo,hi,edge,vis,safe,dense,?_⟩
  intro t
  have up : 0<u := by omega
  have kp : 0<k-1 := by omega
  have den : 0<(((k-1:ℕ):ℝ)*u) := mul_pos (by exact_mod_cast kp) (by exact_mod_cast up)
  have bp : 0<fraction k u := div_pos (by exact_mod_cast (show 0<k by omega)) den
  have bn : k ≤ (k-1)*u := hu.trans (Nat.le_mul_of_pos_left _ kp)
  have b1 : fraction k u ≤ 1 := (div_le_one den).2 (by exact_mod_cast bn)
  have kh : k≤height k u := hu.trans (by
    simpa only [height,pow_one] using (Nat.pow_le_pow_right up (show 1≤k+12 by omega)))
  have levelT : (level (V:=V k u) k).card = (height k u).choose k := by simp [level,V]
  have nn : 0<(level (V:=V k u) k).card := levelT ▸ Nat.choose_pos kh
  have budget_ok (a:ℕ) (ha : a≤ t*height k u*budget k u) :
      4*a ≤ t*(level (V:=V k u) k).card := by
    rw [levelT]
    calc
      4*a ≤ 4*(t*height k u*budget k u) := Nat.mul_le_mul_left _ ha
      _ = t*(budget k u*(4*height k u)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
  refine ⟨Prefix.assignments_sound H R safe,?_,?_⟩
  · intro G cost wid sound
    exact Prefix.full_models_bound k hk H R G edge non nn (levelT ▸ dense)
      (budget_ok _ cost) wid sound _ bp b1 sample
  · intro m Gs cost wid cover
    simpa only [Fintype.card_fin] using (Prefix.cover_size k hk H R Gs edge non nn (levelT ▸ dense)
      safe (fun a => budget_ok _ (cost a)) wid cover _ bp b1 sample)
end ExactWidth.Hard
