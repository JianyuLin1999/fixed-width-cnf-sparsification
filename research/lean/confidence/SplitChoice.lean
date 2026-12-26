import SplitLoss
import SplitBinary

/-!
# A complementary pair or a uniform multiplicative gap
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}

def Complementary (f : I → Finset V) (J : Finset I) :=
  ∃ P Q, RowAt f J P ∧ RowAt f J Q ∧ Disjoint P Q ∧ P ∪ Q = J

theorem Family.alternative (h : Family W w f T) (hc : 1 < J.card) :
    Complementary f J ∨ (J.card : ℝ) ≤ cut (left W w f T J) := by
  obtain ⟨P,Q,p,hy⟩ := h.oriented hc
  by_cases he : J ⊆ P ∪ Q
  · exact Or.inl ⟨P,Q,p.first,p.second,p.apart,
      Subset.antisymm (union_subset p.first.sub.1 p.second.sub.1) he⟩
  obtain ⟨i,hi,ho⟩ := not_subset.mp he
  obtain ⟨hip,hiq⟩ := not_or.mp (mt mem_union.mpr ho)
  have ha := (h.binary P).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (left_drop (T:=T) (W:=W) (w:=w) p.first le_rfl))
  have hb := (h.binary Q).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (left_drop (T:=T) p.second hy))
  right
  refine (h.sides p).trans (scaled (h.gain p.first) ha hb (h.loss p hi hip hiq (by positivity) ?_))
  intro R hr
  exact (h.binary R).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    ((h.price_drop hr).trans (sub_le_sub (left_drop p.second hy) le_rfl)))

theorem Family.has_split (h : Family W w f T) (hc : 1 < J.card)
    (hn : cut (left W w f T J) < (J.card:ℝ)) : Complementary f J :=
  (h.alternative hc).resolve_right hn.not_ge

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
