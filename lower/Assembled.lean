import MainBound
import SampleBridge

/-! Assembly of the sampled block and the bound for all signed formulas.
The two quantitative hypotheses on the sampling scheme are explicit. -/
namespace Phase9.Assembled
open Finset Phase3.StandardModel Phase9.LocalBarrier Phase9.MainBound Phase9.SampleBridge
open scoped Classical
variable (V : Type*) [Fintype V] [DecidableEq V]

def Room (s M q m0 : ℕ) : Prop :=
  (Fintype.card (Code V)) * (M.choose q*m0^q*((Fintype.card V).choose s)^(M-q))+
     (Fintype.card V).choose s*(M.choose 2*((Fintype.card V).choose s)^(M-2)) <
     ((Fintype.card V).choose s)^M
def Thin (s m0 : ℕ) : Prop :=
  ∀ (K : Finset (Finset V)) (N : Finset V → Finset V),
    (∀ P∈K,P.card≤2 ∧ (N P).card≤3 ∧ Disjoint P (N P)) →
    (level (V:=V) 3).card ≤ 24*((level 3).filter (fun e => ¬avoids K e)).card →
    ((level s).filter (survives K N)).card≤m0
/-- One finite nonempty collection of genuinely legal residuals and one
explicit positive block formula work simultaneously for every product size
and every sparse sound signed piece. -/
theorem finite_instance (s M q m0 : ℕ) (β : ℝ) (room : Room V s M q m0)
    (thin : Thin V s m0) (mn : 0<M) (density : 2*(M*s.choose 3)≤(Fintype.card V).choose 3)
    (hpos : 0<(Fintype.card V).choose 3)
    (qfrac : (q:ℝ)≤β*(M:ℝ)) (bp : 0<β) (b1 : β≤1) :
    ∃ R H : Finset (Finset V), R⊆level s ∧ R.card=M ∧ (∀ e∈H,e.card=3) ∧
      (Fintype.card V).choose 3≤2*H.card ∧ (∀ Z∈R,∀ e∈H,¬e⊆Z) ∧ Sample R β ∧
      ∀ t (G : Formula (Fin t × V)),
        4*G.card≤t*(Fintype.card V).choose 3 → (∀ c∈G,c.card≤3) →
        (∀ z,models G z → models (input t H) z) →
        ((accepted G R).card:ℝ)≤(M:ℝ)^t*β^((t:ℝ)/24) := by
  classical
  obtain ⟨R,lev,sz,dense,valid,rare⟩ := gadget (V:=V) s M q m0 room
  let H := missing R
  have trip (e : Finset V) (he : e∈H) : e.card=3 :=
    (mem_powersetCard.mp (mem_sdiff.mp he).1).2
  have dens : (Fintype.card V).choose 3≤2*H.card := by change _≤2*(missing R).card;omega
  have sample : Sample R β := by
    intro K N kw hurt
    have hc := (rare K N (fun P hp=>⟨(kw P hp).1,(kw P hp).2.1⟩) (thin K N kw hurt)).le
    rw [sz]
    exact (by exact_mod_cast hc : ((R.filter (survives K N)).card:ℝ)≤q).trans qfrac
  refine ⟨R,H,lev,sz,trip,dens,valid,sample,?_⟩
  intro t G budget width sound
  convert! full_bound H R G trip (card_pos.mp (sz ▸ mn)) (by simpa [level] using hpos)
    (by simpa [level] using dens) (by simpa [level] using budget) width sound β bp b1 sample using 1
  rw [sz]
end Phase9.Assembled
