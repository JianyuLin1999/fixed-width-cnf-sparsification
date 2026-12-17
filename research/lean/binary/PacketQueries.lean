import PacketForcing

/-!
# An arbitrary implication system leaves almost all singletons clean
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

theorem Base.scarce (ha : Base Z D e t u a) (hf : Flat I W q) (hw : W.Nonempty)
    (hi : i ∈ I) (hs : Fees K h M D.card p a R q)
    (hr : 0 < R) (hR : t*(K*D.card)*(2*D.card) ≤ R)
    (he : Queries (letters D Z e) I W i A f) : t*A.card < 4*h := by
  have hl := ha.no_internal hf hw hi hs he
  have hh : 0 < h := (Nat.zero_le _).trans_lt hl
  let B := A.filter fun v => (f v).1 ≠ i
  by_contra! hlarge
  have hc : 3*h ≤ t*B.card := by
    have heq := congrArg (t * ·) (card_filter_add_card_filter_not (s:=A) (fun v => (f v).1 = i))
    rw [Nat.mul_add] at heq
    change t*(A.filter fun v => (f v).1 = i).card + t*B.card = t*A.card at heq
    omega
  rcases ha.external hh hc hr hR f with ⟨S,hS,hc,hd⟩ | ⟨E,hE,hT⟩
  · exact ha.shared hf hw hi hs he (hS.trans (filter_subset _ _)) hc hd
  obtain ⟨b,hb,hbig⟩ := frequent hf hw hi hE hs.nn hs.external
  have hy : ∀ v ∈ B ∩ letters D Z e b, (f v).1 ∈ I ∧ (f v).1 ≠ i ∧
      ∀ w ∈ W.filter (fun w => w i = b), knows (letters D Z e) w (f v) := by
    intro v hv
    obtain ⟨hv,hv'⟩ := mem_inter.mp hv
    obtain ⟨ha,hn⟩ := mem_filter.mp hv
    refine ⟨he.free v ha,hn,?_⟩
    intro w hw
    exact he.rescue v ha w (mem_filter.mp hw).1 (by rwa [(mem_filter.mp hw).2])
  obtain ⟨T,ht,hh'⟩ := ha.covers hf hi hs (filter_subset _ _)
    (fun _ hw => (mem_filter.mp hw).2) hbig hy
  exact hT b hb T ht hh'

theorem Base.avoid_two (ha : Base Z D e t u a) (hf : Flat I W q) (hw : W.Nonempty)
    (hs : Fees K h M D.card p a R q) {T : Finset (Fin m × Fin h)}
    (hc : T.card ≤ 2) (ht : ∀ y ∈ T, y.1 ∈ I) :
    ∃ w ∈ W, ∀ y ∈ T, ¬knows (letters D Z e) w y := by
  by_contra! hb
  have hu := ha.cost hf _ ht
  rw [filter_true_of_mem hb,Nat.cast_mul (m := T.card)] at hu
  have hq := hs.nn
  have hh := hu.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (show (T.card:ℝ) ≤ 2 by exact_mod_cast hc) (by positivity)) (by positivity))
  have hv := mul_lt_mul_of_pos_left hs.two (Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hw))
  linarith only [hh,hv]


end
end Flagship.Folded
