import SeventeenDoubleCharge

/-!
# Four directed differences exclude exactly two partitions into triples
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W U X Y : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J Q P A B : Finset I} {i j k : I}

variable {S : Finset I} {x y u v c d : I}

private theorem double_charge (ha : A ⊆ Q) (hb : B ⊆ Q)
    (hx : x ∈ A ∩ B) (hy : y ∈ A ∩ B)
    (hu : u ∈ (Q \ A) ∩ (Q \ B)) (hv : v ∈ (Q \ A) ∩ (Q \ B))
    (hc : c ∈ A \ B) (hd : d ∈ B \ A)
    (ht : 3 ≤ S.card → S = A ∨ S = Q \ A ∨ S = B ∨ S = Q \ B) :
    exactFee A S + exactFee (Q \ A) S + exactFee B S + exactFee (Q \ B) S +
    (edgeFee {x} y S + edgeFee {y} x S + edgeFee {u} v S + edgeFee {v} u S) ≤
    paidFee c S + paidFee d S := by
  by_cases hr : S = A ∨ S = Q \ A ∨ S = B ∨ S = Q \ B
  · obtain ⟨xa,xb⟩ := mem_inter.mp hx
    obtain ⟨ya,yb⟩ := mem_inter.mp hy
    obtain ⟨hu,hu'⟩ := mem_inter.mp hu
    obtain ⟨hv,hv'⟩ := mem_inter.mp hv
    obtain ⟨uq,ua⟩ := mem_sdiff.mp hu
    obtain ⟨vq,va⟩ := mem_sdiff.mp hv
    have ub := (mem_sdiff.mp hu').2
    have vb := (mem_sdiff.mp hv').2
    obtain ⟨ca,cb⟩ := mem_sdiff.mp hc
    obtain ⟨db,da⟩ := mem_sdiff.mp hd
    have ac : A ≠ Q \ A := fun e => (mem_sdiff.mp (e ▸ xa : x ∈ Q \ A)).2 xa
    have bc : B ≠ Q \ B := fun e => (mem_sdiff.mp (e ▸ xb : x ∈ Q \ B)).2 xb
    have ab : A ≠ B := fun e => cb (e ▸ ca)
    have ab' : A ≠ Q \ B := fun e => (mem_sdiff.mp (e ▸ xa : x ∈ Q \ B)).2 xb
    have a'b : Q \ A ≠ B := fun e => (mem_sdiff.mp (e.symm ▸ xb : x ∈ Q \ A)).2 xa
    have a'b' : Q \ A ≠ Q \ B := fun e =>
      (mem_sdiff.mp (show c ∈ Q \ A from e.symm ▸ mem_sdiff.mpr ⟨ha ca,cb⟩)).2 ca
    rcases hr with rfl|rfl|rfl|rfl <;>
      simp [exactFee,edgeFee,paidFee,xa,xb,ya,yb,uq,ua,ub,vq,va,vb,ca,cb,db,da,ha ca,hb db,
        ac,bc,ab,ab',a'b,a'b',Ne.symm ac,Ne.symm bc,Ne.symm ab,Ne.symm ab',Ne.symm a'b,Ne.symm a'b']
  have hsmall : S.card ≤ 2 := by have := mt ht hr; omega
  push Not at hr
  simpa [exactFee,hr.1,hr.2.1,hr.2.2.1,hr.2.2.2] using
    SixChoice.small_charge hx hy hu hv hc hd hsmall

theorem SixChoice.double_split (a : SixChoice W w f T J Q)
    (ho : ∀ i, Pure H W w T (f i)) (ha : RowAt f Q A) (hb : RowAt f Q B)
    (he : A.card = 3) (hf : B.card = 3) (hc : (A ∩ B).card = 2)
    (hd : ((Q \ A) ∩ (Q \ B)).card = 2)
    (hu : ∀ S, RowAt f Q S → 3 ≤ S.card →
      S = A ∨ S = Q \ A ∨ S = B ∨ S = Q \ B) : False := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < (A ∩ B).card by omega)
  obtain ⟨u,hu',v,hv,huv⟩ := one_lt_card.mp (show 1 < ((Q \ A) ∩ (Q \ B)).card by omega)
  obtain ⟨c,hc'⟩ := card_pos.mp (show 0 < (A \ B).card by rw [card_sdiff,inter_comm];omega)
  obtain ⟨d,hd'⟩ := card_pos.mp (show 0 < (B \ A).card by rw [card_sdiff];omega)
  have h := a.bad.fam.fees_le (Q:=Q)
    (g:=fun S => exactFee A S + exactFee (Q \ A) S + exactFee B S + exactFee (Q \ B) S +
      (edgeFee {x} y S + edgeFee {y} x S + edgeFee {u} v S + edgeFee {v} u S))
    (h:=fun S => paidFee c S + paidFee d S)
    (fun S hs => double_charge ha.sub.1 hb.sub.1 hx hy hu' hv hc' hd' (hu S hs))
  simp only [fees_add] at h
  have ha' : (Q \ A).card = 3 := by rw [card_sdiff_of_subset ha.sub.1,a.size,he]
  have hb' : (Q \ B).card = 3 := by rw [card_sdiff_of_subset hb.sub.1,a.size,hf]
  have xq := ha.sub.1 (mem_inter.mp hx).1
  have yq := ha.sub.1 (mem_inter.mp hy).1
  have uq := (mem_sdiff.mp (mem_inter.mp hu').1).1
  have vq := (mem_sdiff.mp (mem_inter.mp hv).1).1
  linarith only [h,a.cheap,a.buy ho (ha.sub.1 (mem_sdiff.mp hc').1),
    a.buy ho (hb.sub.1 (mem_sdiff.mp hd').1),a.large_fee ho ha he,a.large_fee ho hb hf,
    a.large_fee ho (a.opposite ho ha he) ha',a.large_fee ho (a.opposite ho hb hf) hb',
    a.difference ho xq yq hxy,a.difference ho yq xq hxy.symm,
    a.difference ho uq vq huv,a.difference ho vq uq huv.symm]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
