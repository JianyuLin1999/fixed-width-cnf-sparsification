import DenseStep

/-!
# Linear families with many edges on every half of the ground set
-/
namespace Flagship.Containers.Routing.Cross.Dense
open Finset Function Fragments Shadow
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {H A : Graph V} {S W E F U Z : Finset V} {u v : V}
variable {k m i l r t n d : ℕ} {q p a b : ℝ}


def regular (H : Graph V) (k : ℕ) (W : Finset V) :=
  LinearEdges H ∧ ∀ E ∈ H, E ⊆ W ∧ E.card = k

def rich (H : Graph V) (k l : ℕ) (W : Finset V) :=
  regular H k W ∧ ∀ S ⊆ W, W.card ≤ 2*S.card → l*W.card ≤ (induced H S).card

theorem initial (W : Finset V) : potential ∅ W ≤ Real.exp W.card := by
  have h0 : potential ∅ W = (large W).card := by simp [potential,mass,induced]
  have hm : (large W).card ≤ 2^W.card := (card_filter_le ..).trans (card_powerset W).le
  rw [h0,show (W.card:ℝ) = W.card * (1:ℝ) from (mul_one _).symm,Real.exp_nat_mul]
  exact (show ((large W).card:ℝ) ≤ 2^W.card by exact_mod_cast hm).trans
    (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _)

theorem build (hk : 2 ≤ k) (hs : space k t W.card) (hi : i ≤ t*W.card) :
    ∃ H, regular H k W ∧ H.card = i ∧
    potential H W ≤ Real.exp ((W.card:ℝ) - (i:ℝ)/(4*divisor k)) := by
  induction i with
  | zero =>
    exact ⟨∅,⟨by simp [LinearEdges],by simp⟩,rfl,by simpa using initial W⟩
  | succ i ih =>
    obtain ⟨H,hh,hc,hm⟩ := ih (by omega)
    obtain ⟨E,he,hs'⟩ := best hk hs (by omega : H.card ≤ t*W.card) fun F hf => (hh.2 F hf).2
    have he' := no_repeat hk he
    refine ⟨insert E H,⟨next_linear hh.1 (mem_filter.mp he).2,?_⟩,?_,?_⟩
    · intro F hf
      rcases mem_insert.mp hf with rfl|h
      · exact mem_powersetCard.mp (mem_filter.mp he).1
      · exact hh.2 _ h
    · rw [card_insert_of_notMem he',hc]
    · refine (step he' hs').trans ((mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans_eq ?_)
      rw [←Real.exp_add,Nat.cast_succ]
      congr 1
      ring

def length (k l : ℕ) := 4 * divisor k * (l+1)

theorem fill (hk : 2 ≤ k) (hs : space k (length k l) W.card) :
    ∃ H, rich H k l W := by
  obtain ⟨H,hh,_,hm⟩ := build hk hs le_rfl
  have hd : 0 < (divisor k:ℝ) := by exact_mod_cast divisor_pos k
  have h0 : (W.card:ℝ) - ((length k l * W.card:ℕ):ℝ)/(4*divisor k) =
      -((l*W.card:ℕ):ℝ) := by
    unfold length
    push_cast
    field_simp
    ring
  rw [h0] at hm
  refine ⟨H,hh,?_⟩
  intro S hS hh
  have hl : S ∈ large W := mem_filter.mpr ⟨mem_powerset.mpr hS,hh⟩
  have he : mass H S ≤ potential H W :=
    single_le_sum (f:=mass H) (fun _ _ => (Real.exp_pos _).le) hl
  have hh' := neg_le_neg_iff.mp (Real.exp_le_exp.mp (he.trans hm))
  exact_mod_cast hh'

def size (k l : ℕ) := 4*k + 2 * divisor k * length k l * k^2

theorem boards (hk : 2 ≤ k) (l : ℕ) :
    0 < size k l ∧ ∃ H : Graph (Fin (size k l)), rich H k l univ := by
  unfold size
  refine ⟨by omega,fill hk ?_⟩
  rw [card_univ,Fintype.card_fin]
  exact ⟨by omega,by omega⟩

end
end Flagship.Containers.Routing.Cross.Dense
