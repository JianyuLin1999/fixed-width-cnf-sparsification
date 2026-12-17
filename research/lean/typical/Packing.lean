import Rows

/-!
# Packing against a fixed family of edge requests

The event allows the subfamily to be chosen after inspecting the host.
The proof counts ordered disjoint requests, without using an independence
axiom. All thresholds and degree bounds can be real.
-/
namespace Typical.Packing
open Finset Trials Signal
open scoped Classical
noncomputable section
variable {E I : Type*} [DecidableEq E] [Fintype E]
variable {q l : ℕ} {S A : Finset I} {r : I → Finset E} {H F : Finset E}
variable {T Δ : ℝ}

def load (S : Finset I) (r : I → Finset E) :=
  ∑ i ∈ S, 1/(2:ℝ)^(r i).card

def packs (S : Finset I) (r : I → Finset E) (H : Finset E) : Finset E → ℕ → ℝ
  | _, 0 => 1
  | F, q+1 => ∑ i ∈ S with Disjoint (r i) F,
      if r i ⊆ H then packs S r H (F ∪ r i) q else 0

omit [Fintype E] in
theorem packs_nonneg (S : Finset I) (r : I → Finset E) (H F : Finset E) (q : ℕ) :
    0 ≤ packs S r H F q := by
  induction q generalizing F with
  | zero => simp [packs]
  | succ q ih =>
    rw [packs]
    refine sum_nonneg fun i _ => ?_
    split
    · exact ih _
    · exact le_rfl

theorem add_request (F G : Finset E) :
    ((hosts F).filter fun H => G ⊆ H) = hosts (F ∪ G) := by
  ext
  simp [union_subset_iff]

theorem request_cost (hd : Disjoint H F) :
    ((hosts (F ∪ H)).card:ℝ) = ((hosts F).card:ℝ) * (1/(2:ℝ)^H.card) := by
  rw [cast_card_hosts,cast_card_hosts,card_union_of_disjoint hd.symm,pow_add]
  ring

theorem total (S : Finset I) (r : I → Finset E) (F : Finset E) (q : ℕ) :
    ∑ H ∈ hosts F, packs S r H F q ≤ ((hosts F).card:ℝ) * load S r^q := by
  induction q generalizing F with
  | zero => simp [packs]
  | succ q ih =>
    simp only [packs]
    rw [sum_comm]
    have hh (i) (hi : i ∈ S.filter (fun i => Disjoint (r i) F)) :
        (∑ H ∈ hosts F, if r i ⊆ H then packs S r H (F ∪ r i) q else 0) ≤
          ((hosts F).card:ℝ) * (1/(2:ℝ)^(r i).card) * load S r ^ q := by
      rw [← sum_filter,add_request,← request_cost (mem_filter.mp hi).2]
      exact ih _
    apply (sum_le_sum hh).trans
    rw [← sum_mul,← mul_sum,pow_succ' _ q,← mul_assoc]
    have hs : 0 ≤ load S r := sum_nonneg fun _ _ => by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity))
      (by positivity)) (pow_nonneg hs _)

def Cap (A : Finset I) (r : I → Finset E) (Δ : ℝ) : Prop :=
  ∀ e, ((A.filter fun i => e ∈ r i).card:ℝ) ≤ Δ

omit [Fintype E] in
theorem excluded (hc : Cap A r Δ) (F : Finset E) :
    ((A.filter fun i => ¬ Disjoint (r i) F).card:ℝ) ≤ (F.card:ℝ)*Δ := by
  classical
  let B := fun e => A.filter fun i => e ∈ r i
  have hs : (A.filter fun i => ¬ Disjoint (r i) F) ⊆ F.biUnion B := by
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    obtain ⟨e,her,hef⟩ := not_disjoint_iff.mp he
    exact mem_biUnion.mpr ⟨e,hef,mem_filter.mpr ⟨hi,her⟩⟩
  have ht := card_biUnion_le (s:=F) (t:=B)
  apply le_trans (Nat.cast_le.mpr ((card_le_card hs).trans ht))
  rw [Nat.cast_sum,← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ (fun e _ => hc e)

omit [Fintype E] in
theorem available (hc : Cap A r Δ) (ha : T ≤ (A.card:ℝ)) (hb : (F.card:ℝ)*Δ ≤ T/2) :
    T/2 ≤ ((A.filter fun i => Disjoint (r i) F).card:ℝ) := by
  have hx := (excluded hc F).trans hb
  have he := card_filter_add_card_filter_not (s:=A) (fun i => Disjoint (r i) F)
  have hh := congrArg Nat.cast (α:=ℕ) (β:=ℝ) he
  rw [Nat.cast_add] at hh
  linarith

omit [Fintype E] in
theorem packs_lower (hT : 0 ≤ T) (hd : 0 ≤ Δ) (hs : A ⊆ S)
    (ha : T ≤ (A.card:ℝ)) (hh : ∀ i ∈ A, r i ⊆ H) (hc : Cap A r Δ)
    (hl : ∀ i ∈ A, (r i).card ≤ l)
    (hb : ((F.card:ℝ)+q*l)*Δ ≤ T/2) :
    (T/2)^q ≤ packs S r H F q := by
  induction q generalizing F with
  | zero => simp [packs]
  | succ q ih =>
    rw [Nat.cast_add,Nat.cast_one] at hb
    have he (i) (hi : i ∈ A.filter (fun i => Disjoint (r i) F)) :
        (T/2)^q ≤ if r i ⊆ H then packs S r H (F ∪ r i) q else 0 := by
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      rw [if_pos (hh i hi)]
      apply ih
      rw [card_union_of_disjoint he.symm,Nat.cast_add]
      apply le_trans _ hb
      exact mul_le_mul_of_nonneg_right (by linarith [show ((r i).card:ℝ) ≤ l by exact_mod_cast hl i hi]) hd
    have h₀ : (F.card:ℝ)*Δ ≤ T/2 :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hd).trans hb
    rw [pow_succ',packs]
    apply (mul_le_mul_of_nonneg_right (available hc ha h₀)
      (show 0 ≤ (T/2)^q by positivity)).trans
    rw [← nsmul_eq_mul,← sum_const]
    apply (sum_le_sum he).trans
    apply sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hs)
    intro i _ _
    split
    · exact packs_nonneg _ _ _ _ _
    · exact le_rfl

def Dense (S : Finset I) (r : I → Finset E) (l : ℕ) (T Δ : ℝ) (H : Finset E) : Prop :=
  ∃ A ⊆ S, T ≤ (A.card:ℝ) ∧ (∀ i ∈ A, r i ⊆ H) ∧ Cap A r Δ ∧
    ∀ i ∈ A, (r i).card ≤ l

theorem packing_probability (hT : 0 < T) (hd : 0 ≤ Δ)
    (hb : (q:ℝ)*l*Δ ≤ T/2) (he : load S r ≤ T/4)
    (B : Finset (Finset E)) (h : ∀ H ∈ B, Dense S r l T Δ H) :
    prob B ≤ 1/(2:ℝ)^q := by
  have hx (H) (hH : H ∈ B) : (T/2)^q ≤ packs S r H ∅ q := by
    obtain ⟨A,hs,ha,hh,hc,hl⟩ := h H hH
    exact packs_lower hT.le hd hs ha hh hc hl (by simpa using hb)
  have hh := markov B (fun H => packs S r H ∅ q) (fun _ => packs_nonneg _ _ _ _ _) hx
  have hs := total S r ∅ q
  rw [cast_card_hosts,card_empty,pow_zero,div_one,show hosts (∅:Finset E) = univ by
    ext; simp] at hs
  have hz : 0 ≤ load S r := sum_nonneg fun _ _ => by positivity
  apply le_of_mul_le_mul_right _ (show 0 < (T/2)^q by positivity)
  apply hh.trans
  apply le_trans (div_le_div_of_nonneg_right hs (show 0 ≤ (2:ℝ)^Fintype.card E by positivity))
  rw [mul_div_cancel_left₀ _ (by positivity)]
  apply (pow_le_pow_left₀ hz he q).trans_eq
  rw [one_div,← inv_pow,← mul_pow]
  congr 1
  ring

end
end Typical.Packing
