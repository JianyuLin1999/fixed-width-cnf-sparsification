import PacketQueries
import BlockRestrictions

/-!
# Positive assignments on a flat section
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
  {Y : Alphabet h M} {N : ℕ} {b₀ : Fin M}

open Rate
variable {G : CNF (m*h)} {z : Fin m → Fin M} {v : Fin h}
variable {B δ α x ε : ℝ} {l : ℕ}
theorem Base.zero (ha : Scene G (letters D Z e) W I z) (hf : Flat I W q)
    (hy : Base Z D e t u a) (hs : Fees K h M D.card p a R q) : test (letters D Z e) I z ∅ ∈ sol G := by
  by_contra hbad
  obtain ⟨c,hc,hh⟩ := blocked_clause hbad
  have hd : (queries I ∅ c).card ≤ 2 :=
    (query_le _ _ _).trans ((card_filter_le _ _).trans (ha.width c hc))
  obtain ⟨w,hw,hno⟩ := hy.avoid_two hf ⟨_,ha.ref⟩ hs hd
    (fun _ hp => (mem_filter.mp hp).2.1)
  obtain ⟨p,hp,hk⟩ := query_at hh ha.frozen ha.ref hw (ha.good w hw c hc) (by simp)
  exact hno p hp hk

theorem Base.few (ha : Scene G (letters D Z e) W I z) (hf : Flat I W q)
    (hy : Base Z D e t u a) (hs : Fees K h M D.card p a R q)
    (hh : 2 ≤ h) (hi : i ∈ I) (hr : 0 < R) (hR : t*(K*D.card)*(2*D.card) ≤ R) :
    t*(dirty G (letters D Z e) I z i).card < 4*h := by
  have hn := fun v (hv : v ∈ dirty G (letters D Z e) I z i) =>
    ha.next (hy.zero ha hf hs) hh hi hv
  have hex : ∀ v : Fin h, ∃ p : Fin m × Fin h, v ∈ dirty G (letters D Z e) I z i →
      p.1 ∈ I ∧ p ≠ (i,v) ∧ ∀ w ∈ W, v ∈ (letters D Z e) (w i) → knows (letters D Z e) w p := by
    intro v
    by_cases hv : v ∈ dirty G (letters D Z e) I z i
    · obtain ⟨p,hp⟩ := hn v hv
      exact ⟨p,fun _ => hp⟩
    · exact ⟨(i,v),fun h => (hv h).elim⟩
  choose f h using hex
  have hq : Queries (letters D Z e) I W i (dirty G (letters D Z e) I z i) f :=
    ⟨fun v hv => (h v hv).1,fun v hv => (h v hv).2.1,fun v hv => (h v hv).2.2⟩
  exact hy.scarce hf ⟨_,ha.ref⟩ hi hs hr hR hq


end
end Flagship.Folded
