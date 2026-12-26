import SplitCapBound
import NineIndex
import SpectrumThreshold

/-!
# A finite list of jump prices equivalent to the graph floor formula
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {A W U X Y S F E D B Z : Finset V} {v₀ u₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

def GraphChecks : Prop :=
  ∀ m : ℕ, 4 ≤ m → m ≤ 137 → threshold 2 (2^m+1) = (m:ℝ)+1

theorem graph_cutoff (test : GraphChecks) (hm : (m:ℝ) ≤ T) (ht : T < m+1) :
    index 2 T = 2^m := by
  have hT := (Nat.cast_nonneg m).trans hm
  refine le_antisymm ?_ (powers (by decide) hm)
  by_contra! hh
  obtain ⟨W,H,w,f,hw,hr,hc,hi,ho⟩ := one_system (realize (r:=2) (by decide) hT)
  obtain ⟨n,_,R,_,a⟩ := (of_optima hw hr hc hi ho).extract_failure ht
    (J:=univ) (by simpa using hh)
  have hl : 2^n+1 ≤ index 2 (left W w f T R) := le_trans a.size
    (a.graph_sub hw hr hc ho)
  have hp := (Nat.cast_nonneg n).trans a.left_gt.le
  by_cases hb : 4 ≤ n
  · have he := (threshold_iff (le_refl 2) hp _).mpr hl
    rw [test n hb a.cutoff] at he
    exact a.cap.not_ge he
  have hu : left W w f T R ≤ 4 := by
    have hn : (n:ℝ) ≤ 3 := by exact_mod_cast (show n ≤ 3 by omega)
    linarith only [a.cap,hn]
  rw [graph_floor hp hu,Nat.floor_eq_iff hp |>.mpr ⟨a.left_gt.le,a.cap⟩] at hl
  omega

theorem graph_checks_iff : GraphChecks ↔
    ∀ T : ℝ, 0 ≤ T → index 2 T = 2 ^ ⌊T⌋₊ := by
  constructor
  · exact fun test T hT => graph_cutoff test (Nat.floor_le hT) (Nat.lt_floor_add_one T)
  intro h m _ _
  have hm : 0 ≤ (m:ℝ)+1 := by positivity
  apply le_antisymm
  · rw [threshold_iff (le_refl 2) hm,h _ hm,←Nat.cast_add_one,Nat.floor_natCast,pow_succ]
    have hp : 0 < (2:ℕ)^m := by positivity
    omega
  obtain ⟨hp,he⟩ := threshold_min (le_refl 2) (2^m+1)
  rw [h _ hp] at he
  by_contra! hu
  have hn := (Nat.floor_lt hp).mpr (by push_cast; exact hu :
    threshold 2 (2^m+1) < ((m+1:ℕ):ℝ))
  have hs := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) (Nat.le_of_lt_succ hn)
  exact (Nat.lt_succ_self _).not_ge (he.trans hs)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
