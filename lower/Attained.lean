import Assembled
import SampleRoom
import DensityScale
import PureThin

/-! End-to-end statement for actual positive inputs and same-variable signed
outputs. Each block has h=u^16 variables; the budget on each output is the
number of input variables times floor(h²/256). -/
namespace Phase9.Attained
open Finset Filter Phase3.StandardModel Phase9.LocalBarrier Phase9.MainBound Phase9.Assembled
open scoped Classical

abbrev B (u : ℕ) := Fin (u^16)
def density (u : ℕ) := (u^16)^2/256
/-- R and H are chosen once, prior to the block count, output or cover. -/
def Hard (u : ℕ) : Prop :=
  ∃ R H : Finset (Finset (B u)),
    R⊆level (3*u) ∧ R.card=u^44 ∧ (∀ e∈H,e.card=3) ∧
    (u^16).choose 3≤2*H.card ∧ (∀ Z∈R,∀ e∈H,¬e⊆Z) ∧
    (∀ t (G : Formula (Fin t × B u)), G.card≤t*u^16*density u → (∀ c∈G,c.card≤3) →
        (∀ z,models G z → models (input t H) z) →
        ((accepted G R).card:ℝ)≤(R.card:ℝ)^t*((u:ℝ)⁻¹)^((t:ℝ)/24)) ∧
    (∀ t k (Gs : Fin k → Formula (Fin t × B u)),
        (∀ a,(Gs a).card≤t*u^16*density u) → (∀ a,∀ c∈Gs a,c.card≤3) →
        (∀ z,models (input t H) z ↔ ∃ a,models (Gs a) z) →
        1≤(k:ℝ)*((u:ℝ)⁻¹)^((t:ℝ)/24))

theorem of_thin (u : ℕ) (hu : 512≤u)
    (thin : Thin (B u) (3*u) (((u^16).choose (3*u))/u^8)) : Hard u := by
  classical
  obtain ⟨s8,half,den,cost⟩ := Phase9.DensityScale.parameters u hu
  have room := Phase9.SampleRoom.parameters (V:=B u) u (3*u) (by omega) (Fintype.card_fin _) s8 half
  have up : 0<u := by omega
  have U : (0:ℝ)<u := by exact_mod_cast up
  have bpos := inv_pos.mpr U
  have b1 : (u:ℝ)⁻¹≤1 := (inv_le_one₀ U).mpr (by exact_mod_cast (show 1≤u by omega))
  have frac : ((u^43:ℕ):ℝ)≤(u:ℝ)⁻¹*↑(u^44) := by
    push_cast
    rw [show 44=43+1 by decide, pow_succ]
    field_simp
    rfl
  have tri : 0<(u^16).choose 3 := Nat.choose_pos (by
    have base := Nat.pow_le_pow_left hu 16
    exact (by decide : 3≤512^16).trans base)
  obtain ⟨R,H,lev,sz,trip,dense,res,sample,one⟩ :=
    finite_instance (B u) (3*u) (u^44) (u^43) (((u^16).choose (3*u))/u^8)
      (u:ℝ)⁻¹ (by simpa [Room] using room) thin (pow_pos up _) (by simpa [mul_assoc] using den)
      (by simpa using tri) frac bpos b1
  have scaled (t m : ℕ) (hm : m≤t*u^16*density u) : 4*m ≤ t*(u^16).choose 3 := by
    calc
      _ ≤ 4*(t*u^16*density u) := Nat.mul_le_mul_left 4 hm
      _ = t*(4*density u*u^16) := by ring
      _ ≤ _ := Nat.mul_le_mul_left t cost
  refine ⟨R,H,lev,sz,trip,by simpa using dense,res,?_,?_⟩
  · intro t G budget wid sound
    rw [sz]
    exact one t G (by simpa using scaled _ _ budget) wid sound
  · intro t k Gs budget wid cover
    have all := cover_size H R Gs trip (card_pos.mp (sz ▸ pow_pos up _))
      (by simpa [level] using tri) (by simpa [level] using dense) res
      (fun a => by simpa [level] using scaled t _ (budget a)) wid cover
      (u:ℝ)⁻¹ bpos b1 sample
    simpa using all

/-- Unconditional. A single block family works uniformly at every repetition
length and for all width-three signed outputs within the density budget. -/
theorem eventually_hard : ∀ᶠ u : ℕ in atTop, Hard u := by
  filter_upwards [eventually_ge_atTop 512,Phase9.PureThin.eventually_pure_thin] with u hu thin
  exact of_thin u hu thin

end Phase9.Attained
