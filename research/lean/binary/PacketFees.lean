import PacketAlternatives

/-!
# Flat sections and the three query costs
-/
namespace Flagship.Folded
open Finset Filter Function Polynomial
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w : ℕ}


variable [Fact p.Prime] {γ : ZMod p}

open Binary
variable {M R : ℕ} {D : Finset (ZMod p)}
  {Z : Fin M → Finset (Point p K)} {e : Fin h → Point p K}
  {A : Finset (Fin h)} {U : Finset (Fin M)}

variable {f : Fin h → Fin m × Fin h} {i : Fin m}

variable {q : ℝ} {W W' : Finset (Fin m → Fin M)} {I : Finset (Fin m)}
  {Y : Alphabet h M} {F G N : ℕ} {b₀ : Fin M}

structure Fees (K h M C p a R : ℕ) (q : ℝ) : Prop where
  nn : 0 ≤ q
  two : 2*q*((C*p*a:ℕ):ℝ) < 1
  internal : q*((p^K+h*(C*p)^2:ℕ):ℝ) < 1
  shared : q*((p^K+R*p*(C*p*a):ℕ):ℝ) < 1
  external : q*((2^R*p^K:ℕ):ℝ) +
    M*(q*(((C*p)^2:ℕ)*q) + q*(((C*p*a:ℕ):ℝ)*q)^K) < 1

theorem Base.support (ha : Base Z D e t u a) {v : Fin h}
    (hk : ∀ w ∈ W, v ∈ letters D Z e (w i)) :
    (supportAt W i).card ≤ D.card*p*a := by
  apply le_trans _ (ha.point v)
  apply card_le_card
  intro b hb
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
  exact mem_filter.mpr ⟨mem_univ _,hk w hw⟩

theorem Base.member_bound (ha : Base Z D e t u a) (hf : Flat I W q)
    (hi : i ∈ I) (v : Fin h) :
    ((W.filter fun w => v ∈ letters D Z e (w i)).card:ℝ) ≤ W.card*q*((D.card*p*a:ℕ):ℝ) :=
  hf.single (filter_subset _ _) hi (ha.support (fun _ hw => (mem_filter.mp hw).2))

theorem frequent (hf : Flat I W q) (hw : W.Nonempty) (hi : i ∈ I)
    {A : Finset (Fin M)} (hc : A.card ≤ F) (hq : 0 ≤ q)
    (hs : q*F + M*(q*(N*q) + q*(a*q)^K) < 1) :
    ∃ v ∉ A, W.card * (q*(N*q) + q*(a*q)^K) <
      ((W.filter fun w => w i = v).card:ℝ) := by
  by_contra! hb
  let L := W.filter fun w => w i ∉ A
  have hl : L.card = ∑ v ∈ Aᶜ, (L.filter fun w => w i = v).card :=
    card_eq_sum_card_fiberwise (f := fun w : Fin m → Fin M => w i) (s := L) (t := Aᶜ) (fun _ hw => mem_compl.mpr (mem_filter.mp hw).2)
  let y := q*(N*q) + q*(a*q)^K
  have hpos : 0 < (W.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hw)
  have hh : (L.card:ℝ) ≤ M * (W.card*y) := by
    rw [hl,Nat.cast_sum]
    refine (sum_le_sum (g := fun _ => W.card*y) ?_).trans ?_
    · intro v hv
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hb v (mem_compl.mp hv))
      exact filter_subset_filter _ (filter_subset _ _)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((card_le_univ _).trans_eq (Fintype.card_fin _))) (by unfold y; positivity)
  have h₁ : ((unitsAt W i A).card:ℝ) ≤ W.card * q * (F:ℝ) :=
    (hf.count hi A).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity))
  have heq : ((unitsAt W i A).card:ℝ) + L.card = W.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := W) (fun w : Fin m → Fin M => w i ∈ A)
  have h₂ := mul_lt_mul_of_pos_left hs hpos
  unfold y at hh
  linarith only [hh,h₁,heq,h₂]


end
end Flagship.Folded
