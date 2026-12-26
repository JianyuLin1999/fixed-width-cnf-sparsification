import PivotEraseFactor
import PivotEraseCount

/-!
# Transferring one charged input to its output
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

variable [DecidableEq V]

theorem record_transfer (ht : Chosen W P p K f) (hg : Frontier W K G (2*k))
    (hq : 0 < q) (ha : draw q < p) {d : Record V} (hd : d ∈ records W G (2*k)) :
    q^d.2.1.card * ex W (draw q) (red W p (draw q) f) (source G d) ≤
      q/2^(5*(2*k)) * ex W (shrunk (draw q)) (red W p (shrunk (draw q)) f) (target G d) := by
  rcases d with ⟨i,F,E⟩
  obtain ⟨_,_,he,hi,hf,hk⟩ := record_iff.mp hd
  have hs := hg.face E he i (hf hi)
  have hm : (E.erase i).card = (E \ F).card + (F.card-1) := by
    rw [card_erase_of_mem (hf hi),card_sdiff_of_subset hf]
    have := card_le_card hf
    omega
  have hl : (E.erase i).card ≤ 2*k :=
    (card_le_card (erase_subset _ _)).trans (hg.rank _ he).2.2
  have hn : k < F.card := by omega
  have hdr := ht.prob.red (draw_pos hq) ha
  have hh := ht.pin_transport (draw_pos hq) ha (R:=E \ F)
    (sdiff_subset.trans (hg.rank _ he).2.1) hs (test_decreasing G F E W)
    (test_ignore (erase_subset i E) G F)
  exact long_compare hq hn hm hl (hdr.lower (fun _ _ _ => pinned_nn _ _ _ _ _)) hh

theorem source_sum (ht : Chosen W P p K f) (hg : Frontier W K G k)
    (hq : 0 < q) (ha : draw q < p) :
    ex W (draw q) (red W p (draw q) f) (fun X => bill q (big G k X)) ≤
      ∑ d ∈ records W G k,
        q^d.2.1.card * ex W (draw q) (red W p (draw q) f) (source G d) := by
  have hs := Split.rem ht.prob.small (draw_pos hq) ha
  have hd := ht.prob.red (draw_pos hq) ha
  have hi : Inside W K (red W p (draw q) f) := hs.inside ht.toTrial
  have hu := hd.le (g:=fun X => bill q (big G k X))
    (h:=fun X => ∑ d ∈ records W G k, q^d.2.1.card * source G d X)
    (fun X hx hm => source_cost hg.rank (hg.safe ht.ideal (hi X hx hm)) hq.le)
  simpa only [ex_sum,ex_scale] using hu

end
end Flagship.Containers.Routing.Erasure
