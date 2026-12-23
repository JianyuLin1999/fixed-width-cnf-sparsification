import LiftZeros

/-!
# Few forced bits per frequent vertex and few vertices per bit value
-/
namespace Flagship.Binary.Lift
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l t s M N K T : ℕ} {p q ε ρ δ α β x y C D R B : ℝ}
variable {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}
variable {i j : Fin m} {v u : Fin h} {G : CNF (m*h)} {w z : Fin m → Fin M}
variable {g : (Fin m → Fin M) → Assignment b} {A : Finset (Fin b)}
variable {V : Existential.Piece (m*h) b}

def locks (Y : Alphabet h M) (W : Finset (Fin m → Fin M))
    (g : (Fin m → Fin M) → Assignment b) (A : Finset (Fin b)) (i : Fin m) (v : Fin h) :=
  A.filter fun j => ∃ c, Fixed g (zeros Y W i v) j c

def sources (Y : Alphabet h M) (W : Finset (Fin m → Fin M))
    (g : (Fin m → Fin M) → Assignment b) (i : Fin m) (j : Fin b) (c : Bool) :=
  univ.filter fun v => Fixed g (zeros Y W i v) j c

theorem few_locks (hL : Loose g A W D) (hd : 1 ≤ D) (ht : 2*h ≤ D^t)
    (hv : v ∉ cold Y W i) : (locks Y W g A i v).card < t := by
  have hh : 0 < h := Fin.pos v
  let J := locks Y W g A i v
  have hx : ((zeros Y W i v).card:ℝ)*D^J.card ≤ W.card := by
    refine hL J (filter_subset _ _) _ (filter_subset _ _) ?_
    intro w hw z hz j hj
    obtain ⟨c,hc⟩ := (mem_filter.mp hj).2
    exact (hc _ hw).trans (hc _ hz).symm
  by_contra! hk
  have hq : 2*(h:ℝ) ≤ D^J.card := ht.trans (pow_le_pow_right₀ hd hk)
  exact not_lt_of_ge ((mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)).trans hx)
    ((div_lt_iff₀ (by positivity)).mp (hot hv))

theorem few_sources (hf : Flat I W q) (hw : W.Nonempty) (hi : i ∈ I)
    (hy : Regular Y N a ρ) (hq : 0 ≤ q) (hL : Loose g A W D) (hd : 1 ≤ D)
    (hs : 1 < (1-q*(4*h:ℝ))*D) {j : Fin b} (hj : j ∈ A) (c : Bool) :
    ((sources Y W g i j c).card:ℝ) < ρ*h := by
  by_contra! hl
  let E := sources Y W g i j c
  let Z := E.biUnion (zeros Y W i)
  have hk : Fixed g Z j c := by
    intro w hw
    obtain ⟨v,hv,hz⟩ := mem_biUnion.mp hw
    exact (mem_filter.mp hv).2 w hz
  have hu := hL {j} (singleton_subset_iff.mpr hj) Z (by
    intro w h
    obtain ⟨v,_,hw⟩ := mem_biUnion.mp h
    exact (mem_filter.mp hw).1)
    (by
      intro w hw z hz x hx
      rw [mem_singleton.mp hx]
      exact (hk _ hw).trans (hk _ hz).symm)
  rw [card_singleton,pow_one] at hu
  have hz := (mul_le_mul_of_nonneg_right (capture hf hi hy hq hl)
    (zero_le_one.trans hd)).trans hu
  have hp : 0 < (W.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hw)
  linarith only [hz,mul_lt_mul_of_pos_left hs hp]

def opponents (Y : Alphabet h M) (W : Finset (Fin m → Fin M))
    (g : (Fin m → Fin M) → Assignment b) (A : Finset (Fin b)) (i : Fin m) (v : Fin h) :=
  univ.filter fun u => ∃ j ∈ A, ∃ c d,
    Fixed g (zeros Y W i v) j c ∧ Fixed g (zeros Y W i u) j d ∧ c ≠ d

theorem few_opponents (hf : Flat I W q) (hw : W.Nonempty) (hi : i ∈ I)
    (hy : Regular Y N a ρ) (hq : 0 ≤ q) (hp : 0 < ρ*h)
    (hL : Loose g A W D) (hd : 1 ≤ D) (ht : 2*h ≤ D^t)
    (hs : 1 < (1-q*(4*h:ℝ))*D) (hv : v ∉ cold Y W i) :
    ((opponents Y W g A i v).card:ℝ) ≤ t*(ρ*h) := by
  obtain ⟨z,hz⟩ := occurs_zero hv
  let J := locks Y W g A i v
  let E (j : Fin b) := sources Y W g i j (!(g z j))
  have hl : opponents Y W g A i v ⊆ J.biUnion E := by
    intro u hu
    obtain ⟨j,hj,c,d,hc,he,hne⟩ := (mem_filter.mp hu).2
    refine mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,c,hc⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    have heq : d = !c := by cases d <;> cases c <;> first | rfl | contradiction
    rw [hc _ hz,← heq]
    exact he
  apply le_trans (Nat.cast_le.mpr ((card_le_card hl).trans card_biUnion_le))
  rw [Nat.cast_sum]
  refine (sum_le_sum (g := fun _ => ρ*h) (fun j hj =>
    (few_sources hf hw hi hy hq hL hd hs (mem_filter.mp hj).1 _).le)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (few_locks hL hd ht hv).le) hp.le

end
end Flagship.Binary.Lift
