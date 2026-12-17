import AdaptiveFamily

/-!
# Counting only active witnesses and discounting unique binary pieces

No common type, number of variables, or even witness multiplicity is
required. In a union mixing unique and ambiguous binary pieces, only
the latter can benefit from the auxiliary alphabet.
-/
namespace Typical.Budget
open Filter Finset Signal Induced Flagship.Projected Flagship.Grouping ProjectedDictionary
open scoped Classical Topology
noncomputable section
variable {n k w a : ℕ} {δ r e : ℝ} {A : Type} {F : CNF (Fin n ⊕ A)}

def usable (F : CNF (Fin n ⊕ A)) : ℕ :=
  if Width F 2 ∧ Flagship.Projected.Unique F then 0 else min (active F).card (F.card-1)

theorem usable_le (F : CNF (Fin n ⊕ A)) : usable F ≤ (active F).card := by
  unfold usable
  split
  · exact Nat.zero_le _
  exact min_le_left _ _

theorem usable_unique (hw : Width F 2) (hu : Flagship.Projected.Unique F) :
    usable F = 0 := if_pos ⟨hw,hu⟩

theorem usable_mem (ht : 2 ≤ w) (hw : Width F w) :
    Proj F ∈ book (Fin n) (usable F) w F.card := by
  unfold usable
  split_ifs with h
  · obtain ⟨G,hg,hc,he⟩ := eliminate_unique h.1 h.2
    have hg' : Width G w := fun C hC => (hg C hC).trans ht
    rw [show Proj F = {x | Sat G x} from Set.ext fun x => (he x).symm]
    exact ((unchanged hg' 0).more le_rfl hc).mem
  unfold book
  rw [min_assoc,min_self]
  exact book_mem hw le_rfl le_rfl

def Required (H : Graph n k) (M : ℕ) (e : ℝ) (δ r : ℝ) : Prop :=
  ∀ {I : Type} {aux : I → Type} (J : Finset I) (F : ∀ i, CNF (Fin n ⊕ aux i)),
    J.card ≤ M → ∀ w : I → ℕ, (∀ i ∈ J, k ≤ w i) → (∀ i ∈ J, Width (F i) (w i)) →
    (distance (accepted J F) (solutions (edges n k) H) : ℝ) ≤
      e * (solutions (edges n k) H).card →
    ∃ i ∈ J, r*n.choose k*Real.log 2 < price n k (w i) (usable (F i)) (F i).card δ

theorem required_piece (hd : 0 < δ) (hd' : δ ≤ 1) (hn : k ≤ n)
    (hk : 2 ≤ k) (hr : r ≤ 1) (hw : k ≤ w) (hf : Width F w)
    (hc : price n k w (usable F) F.card δ ≤ r*n.choose k*Real.log 2) :
    piece F ∈ adaptive n k δ r := by
  by_cases h : 0 < F.card
  · have hs := fits hd hd' (by omega : 0 < n) hr hc
    have hp := (Nat.le_mul_of_pos_right _ (by omega : 0 < w)).trans hs
    exact join (usable_mem (hk.trans hw) hf) hw ((Nat.le_mul_of_pos_left _ h).trans hs) hp hc
  exact finite_piece hd hd' hn (by omega) hr hw hf le_rfl le_rfl
    (by simpa only [price,show F.card=0 by omega,Nat.cast_zero,zero_mul,add_zero] using hc)

theorem required {M : ℕ} {H : Graph n k} (hd : 0 < δ) (hd' : δ ≤ 1) (hn : k ≤ n)
    (hk : 2 ≤ k) (hr : r ≤ 1)
    (hout : H ∉ successes (edges n k) (adaptive n k δ r) M e) :
    Required H M e δ r := by
  intro I aux J F hM w hw hf herr
  by_contra! ht
  exact hout (list_family H J F hM (fun i hi => required_piece hd hd' hn hk hr
    (hw i hi) (hf i hi) (ht i hi)) herr)

end
end Typical.Budget
