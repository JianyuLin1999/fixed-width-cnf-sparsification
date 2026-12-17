import RobustRounds

/-!
# An exponential avoidance theorem from sets requiring many deletions
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


variable {h s m j : ℕ} {X D Z : Finset V} {u : ℝ}

/-- Every independent set omits at least h members of each set in A. -/
def Resists (H A : Graph V) (h : ℕ) : Prop :=
  ∀ I, Legal H I → Far A h I

/-- A family A can certify a tail bound even when it has much larger rank than H. -/
def Certificate (q : ℝ) (H : Graph V) (W : Finset V) (h k : ℕ) : Prop :=
  ∃ A, (∀ E ∈ A, E ⊆ W ∧ E.card < h * 2^k) ∧
    Resists H A h ∧ Heavy q ((1/2:ℝ)^h) A

def okay (H : Graph V) (X : Finset V) : ℝ := if Legal H X then 1 else 0

theorem by_distance (hh : 0 < h) (hq : 0 ≤ q) (ha : 1024*q ≤ a)
    (m : ℕ) (hc : Certificate q H W h k) :
    law W (m*a) (okay H) ≤ ceilingP h k m := by
  obtain ⟨A,hw,hs,ht⟩ := hc
  have hu : Heavy q (remaining h k) A := fun G hg =>
    (sub_le_self _ (by positivity)).trans (ht G hg)
  have ha' : 0 ≤ a := le_trans (by positivity) ha
  refine (law_mono (by positivity : 0 ≤ (m:ℝ)*a) ?_).trans (shortfall hh hq ha m k hw hu)
  intro X _
  unfold okay miss
  by_cases hl : Legal H X
  · rw [if_pos hl,if_pos (hs _ hl)]
  · rw [if_neg hl]
    split <;> norm_num

omit [DecidableEq V] in
theorem law_okay (W : Finset V) (H : Graph V) (a : ℝ) :
    law W a (okay H) = downMass (odds a) (Legal H) W / (Real.exp a)^W.card := by
  simp only [law,op,okay,downMass,downWeight,mul_ite,mul_one,mul_zero]

theorem log_okay (he : ∀ E ∈ H, E.Nonempty) (ha : 0 ≤ a) (W : Finset V) :
    0 < law W a (okay H) ∧ Real.log (law W a (okay H)) = - loss (odds a) H W := by
  have hl : Legal H ∅ := fun E hm hs => (he E hm).ne_empty (subset_empty.mp hs)
  have ht := zero_lt_one.trans_le (at_least_one (odds_nonneg ha) hl W)
  have hp : 0 < downMass (odds a) (Legal H) W := by simpa [sectionMass] using ht
  rw [law_okay]
  refine ⟨by positivity,?_⟩
  rw [Real.log_div hp.ne' (by positivity),Real.log_pow,Real.log_exp,
    loss,odds_one,Real.log_exp]
  ring

theorem ceiling_log (h k m : ℕ) :
    Real.log (ceilingP h k m) = (2*(k:ℝ)-m)*h*Real.log 2 := by
  unfold ceilingP
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,
    Real.log_pow,Real.log_div (by norm_num) (by norm_num),Real.log_one,
    Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem exponential (hh : 0 < h) (hq : 0 ≤ q) (ha : 1024*q ≤ a)
    (he : ∀ E ∈ H, E.Nonempty) (m : ℕ) (hc : Certificate q H W h k) :
    ((m:ℝ)-2*k)*h*Real.log 2 ≤ loss (odds (m*a)) H W := by
  have ha' : 0 ≤ a := le_trans (by positivity) ha
  obtain ⟨hp,hp'⟩ := log_okay he (by positivity : 0 ≤ (m:ℝ)*a) W
  have ht := Real.log_le_log hp (by_distance hh hq ha m hc)
  rw [hp',ceiling_log] at ht
  linarith

end
end Flagship.Containers.Routing
