import VertexBill

/-!
# Two fixed support fractions suffice

The first round assigns at most one vertex per region. If such a region
were offered another vertex at the second fraction, its area would exceed
its budget. Each remaining region can pay for at most two vertices.
-/
namespace Typical.FirstWindow
open Finset Extensions Signal Induced Blocks Packing Profile Filter Links Face
open scoped Classical Topology
noncomputable section
variable {n : ℕ} {H R : Graph n 2} {x y z q u w d : ℝ} {S : Point n}
variable {I : Finset (Graph n 2)} {F : Graph n 2 → Point n}

def Locked (H : Graph n 2) (z q d : ℝ) (R : Graph n 2) (S : Point n) :=
  S.card ≤ 1 ∧ (S.card = 1 → d*n.choose 2 <
    ((occupied H R S).card:ℝ) + (z/4-q/16)*n.choose 2)

def Next (H : Graph n 2) (F : Graph n 2 → Point n) (z q : ℝ) (R : Graph n 2) (S : Point n) :=
  (F R = ∅ ∧ Billed H 2 z q R S) ∨ ((F R).card = 1 ∧ S = F R)

theorem lock (hn : 2 ≤ n) (hs : Small I d)
    (hy : y = 1 ∨ (d < bill u w 2 ∧ d < u/4+(z/4-q/16) ∧ Advance H I y u w)) :
    ∃ F, Valid I (Locked H z q d) F ∧ (n:ℝ) ≤ (I.biUnion F).card + y*n := by
  rcases hy with rfl | ⟨hd,hd',ha⟩
  · exact ⟨_,valid_empty I (fun _ _ => by simp [Locked]),by simp⟩
  obtain ⟨F,hF,hc⟩ := first_round (k:=1) hn hs hd ha
  refine ⟨F,⟨hF.apart,?_⟩,hc⟩
  intro R hr
  obtain ⟨hq,hw⟩ := hF.property R hr
  refine ⟨hq,?_⟩
  intro he
  rw [he,bill_one] at hw
  have h₁ := mul_lt_mul_of_pos_right hd' (Nat.cast_pos.mpr (Nat.choose_pos hn))
  linarith only [h₁,hw]

theorem second_round (hn : 2 ≤ n) (hs : Small I d) (hd : d < bill z q 3)
    (ha : Advance H I x z q) (hF : Valid I (Locked H z q d) F) :
    ∃ G, Valid I (Next H F z q) G ∧ (n:ℝ) ≤ (I.biUnion G).card + x*n := by
  have hp : Valid I (Next H F z q) F := by
    refine ⟨hF.apart,?_⟩
    intro R hr
    by_cases h : F R = ∅
    · exact Or.inl ⟨h,by rw [h]; exact billed_empty _ _ _ _ _⟩
    have hne := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
    exact Or.inr ⟨Nat.le_antisymm (hF.property R hr).1 hne,rfl⟩
  apply saturate hp ha
  intro R hr S hS v hv he
  rcases hS with ⟨h₀,h⟩ | ⟨h₁,rfl⟩
  · exact Or.inl ⟨h₀,billed_step hn (hs R hr) hd h v hv he⟩
  rw [h₁,Nat.cast_one,one_mul] at he
  exact ((hF.property R hr).2 h₁).not_ge (he.trans (area H _ (hs R hr))) |>.elim

theorem combined_size {G : Graph n 2 → Point n} (h : Valid I (Next H F z q) G) :
    (I.biUnion F).card + (I.biUnion G).card ≤ 2*I.card := by
  have hh (R) (hr : R ∈ I) : (F R).card + (G R).card ≤ 2 := by
    rcases h.property R hr with ⟨h₀,hb⟩|⟨h₁,hg⟩
    · simpa only [h₀,card_empty,zero_add] using (show (∅ : Point n).card + (G R).card ≤ 2
        by simpa using hb.1)
    rw [hg,h₁]
  apply le_trans (Nat.add_le_add card_biUnion_le card_biUnion_le)
  rw [← sum_add_distrib]
  apply (sum_le_sum hh).trans_eq
  rw [sum_const,smul_eq_mul,mul_comm]

theorem two_rounds (hn : 2 ≤ n) (hs : Small I d)
    (hx : d < bill z q 3) (ha : Advance H I x z q)
    (hy : y = 1 ∨ (d < bill u w 2 ∧ d < u/4+(z/4-q/16) ∧ Advance H I y u w)) :
    (1-(x+y)/2)*n ≤ (I.card:ℝ) := by
  obtain ⟨F,hF,hc⟩ := lock hn hs hy
  obtain ⟨G,hG,hc'⟩ := second_round hn hs hx ha hF
  have hb := (Nat.cast_le (α:=ℝ)).mpr (combined_size hG)
  push_cast at hb
  linarith only [hc,hc',hb]

end
end Typical.FirstWindow
