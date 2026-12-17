import PacketShared

/-!
# Large conditional sections can force at most a few packets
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

theorem Base.covers (ha : Base Z D e t u a) (hf : Flat I W q) (hi : i ∈ I)
    (hs : Fees K h M D.card p a R q) (hz : W' ⊆ W) (hb : ∀ w ∈ W', w i = b₀)
    (hl : W.card * (q*(((D.card*p)^2:ℕ)*q) + q*(((D.card*p*a:ℕ):ℝ)*q)^K) < (W'.card:ℝ))
    (hd : ∀ v ∈ A, (f v).1 ∈ I ∧ (f v).1 ≠ i ∧
      ∀ w ∈ W', knows (letters D Z e) w (f v)) :
    ∃ T : Finset (Atom p K m), T.card ≤ K*D.card ∧ A ⊆ T.biUnion (prelines D e f) := by
  let J := A.image fun v => (f v).1
  have hq := hs.nn
  have hj : J ⊆ I := by
    intro j hj
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    exact (hd v hv).1
  have hn : i ∉ J := by
    intro hi'
    obtain ⟨v,hv,hv'⟩ := mem_image.mp hi'
    exact (hd v hv).2.1 hv'
  have hx : ∀ j ∈ J, (supportAt W' j).card ≤ D.card*p*a := by
    intro j hj
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    exact ha.support (v := (f v).2) (hd v hv).2.2
  rw [mul_add,← mul_assoc (W.card:ℝ) q,← mul_assoc (W.card:ℝ) q] at hl
  have hsmall : J.card ≤ K := by
    by_contra! h
    have hu : ((D.card*p*a:ℕ):ℝ)*q ≤ 1 := by
      nlinarith only [hs.two,show 0 ≤ ((D.card*p*a:ℕ):ℝ)*q by positivity]
    have hh := (hf.source hq hz hi hb hj hn hx).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hu h.le) (by positivity))
    exact hl.not_ge (hh.trans (le_add_of_nonneg_left (by positivity)))
  have hfit : ∀ j ∈ J, ∃ z, ∀ v ∈ A, (f v).1 = j → e (f v).2 ∈ packet D z := by
    intro j hj'
    have hp : (D.card*p)^2 < (supportAt W' j).card := by
      by_contra! h
      have hv := hf.source hq hz hi hb (singleton_subset_iff.mpr (hj hj'))
        (show i ∉ ({j} : Finset _) from fun he => hn ((mem_singleton.mp he).symm ▸ hj'))
        (a:=(D.card*p)^2) (fun l hl => (mem_singleton.mp hl).symm ▸ h)
      rw [card_singleton,pow_one] at hv
      exact hl.not_ge (hv.trans (le_add_of_nonneg_right (by positivity)))
    let B := (A.filter fun v => (f v).1 = j).image fun v => (f v).2
    have hb' : ∀ b ∈ supportAt W' j, B ⊆ letters D Z e b := by
      intro b hb v hv
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      have h := (hd x hx).2.2 w hw
      unfold knows at h
      rwa [hx'] at h
    obtain ⟨z,hz⟩ := ha.fit hp hb'
    exact ⟨z,fun v hv he => hz _ (mem_image_of_mem _ (mem_filter.mpr ⟨hv,he⟩))⟩
  choose! z hz' using hfit
  let T := fun j => shadows D j (z j)
  refine ⟨J.biUnion T,(card_biUnion_le_card_mul J T D.card
    (fun _ _ => card_image_le)).trans (Nat.mul_le_mul_right _ hsmall),?_⟩
  intro v hv
  have hj' : (f v).1 ∈ J := mem_image_of_mem _ hv
  obtain ⟨x,hx,hv⟩ := mem_biUnion.mp (to_prelines (f:=f) (v:=v) rfl (hz' _ hj' v hv rfl))
  exact mem_biUnion.mpr ⟨x,mem_biUnion.mpr ⟨_,hj',hx⟩,hv⟩


end
end Flagship.Folded
