import AdditiveDichotomyRebuild.BinaryFramedListFoldCore
import AdditiveDichotomyRebuild.CodecSizeBounds

/-! Successful decoding determines the actual escaped prefix, including
the original payload bits of noncanonical natural numbers. -/
namespace AdditiveDichotomyRebuild.ComputationalBitModel

open BinaryFramedListFold (stream)
open Computability
set_option backward.isDefEq.respectTransparency false

theorem stream_append_fields (xs ys : List Binary) :
    stream (xs++ys) = stream xs ++ stream ys := by
  simp only [stream,List.flatMap_append]

def Codec.BlockShape {α : Type} (codec : Codec α) (count : α → ℕ) : Prop :=
  ∀ bits a rest, codec.get bits = some (a,rest) →
    ∃ fields : List Binary, fields.length = count a ∧ bits = stream fields ++ rest ∧
      ∀ tail, codec.get (stream fields ++ tail) = some (a,tail)

theorem Codec.blockShape_binary : binaryCodec.BlockShape (fun _ => 1) := by
  intro bits payload rest h
  change readBlock bits = some (payload,rest) at h
  refine ⟨[payload],rfl,?_,?_⟩
  · simpa only [stream,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      readBlock_eq_some_input bits payload rest h
  · intro tail
    change readBlock (stream [payload] ++ tail) = _
    simp only [stream,List.flatMap_cons,List.flatMap_nil,List.append_nil,readBlock_block_append]

theorem Codec.blockShape_nat : natCodec.BlockShape (fun _ => 1) := by
  intro bits a rest h
  cases hr : readBlock bits with
  | none => simp [natCodec,hr] at h
  | some p =>
    rcases p with ⟨payload,tail⟩
    have he : (decodeNat payload,tail) = (a,rest) := by simpa [natCodec,hr] using h
    cases he
    refine ⟨[payload],rfl,?_,?_⟩
    · simpa only [stream,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
        readBlock_eq_some_input bits payload rest hr
    · intro t
      simp only [stream,List.flatMap_cons,List.flatMap_nil,List.append_nil,natCodec,
        readBlock_block_append,Option.map_some]

theorem Codec.BlockShape.pair {α β : Type} {ca : Codec α} {cb : Codec β}
    {na : α → ℕ} {nb : β → ℕ} (ha : ca.BlockShape na) (hb : cb.BlockShape nb) :
    (ca.pair cb).BlockShape (fun p => na p.1 + nb p.2) := by
  intro bits a rest h
  cases hca : ca.get bits with
  | none => simp [Codec.pair,hca] at h
  | some p =>
    rcases p with ⟨x,mid⟩
    cases hcb : cb.get mid with
    | none => simp [Codec.pair,hca,hcb] at h
    | some q =>
      rcases q with ⟨y,tail⟩
      have he : ((x,y),tail) = (a,rest) := by simpa [Codec.pair,hca,hcb] using h
      cases he
      obtain ⟨xs,hxs,he,cxs⟩ := ha bits x mid hca
      obtain ⟨ys,hys,hmid,cys⟩ := hb mid y rest hcb
      refine ⟨xs++ys,by simp only [List.length_append,hxs,hys],?_,?_⟩
      · rw [he,hmid,stream_append_fields,List.append_assoc]
      · intro t
        rw [stream_append_fields,List.append_assoc]
        simp [Codec.pair,cxs,cys]

theorem readMany_blockShape {α : Type} {c : Codec α} {count : α → ℕ} (hc : c.BlockShape count)
    (n : ℕ) (bits : Binary) (as : List α) (rest : Binary)
    (h : readMany c n bits = some (as,rest)) :
    ∃ fields : List Binary, fields.length = (as.map count).sum ∧ bits = stream fields ++ rest ∧
      ∀ tail, readMany c n (stream fields ++ tail) = some (as,tail) := by
  induction n generalizing bits as rest with
  | zero =>
    have he : ([],bits) = (as,rest) := by simpa [readMany] using h
    cases he
    exact ⟨[],rfl,rfl,fun _ => rfl⟩
  | succ n ih =>
    cases hx : c.get bits with
    | none => simp [readMany,hx] at h
    | some p =>
      rcases p with ⟨x,mid⟩
      cases ht : readMany c n mid with
      | none => simp [readMany,hx,ht] at h
      | some q =>
        rcases q with ⟨ys,tail⟩
        have he : (x::ys,tail) = (as,rest) := by simpa [readMany,hx,ht] using h
        cases he
        obtain ⟨fs,hfs,he,cf⟩ := hc bits x mid hx
        obtain ⟨gs,hgs,hm,cg⟩ := ih mid ys rest ht
        refine ⟨fs++gs,by simp only [List.length_append,hfs,hgs,List.map_cons,List.sum_cons],?_,?_⟩
        · rw [he,hm,stream_append_fields,List.append_assoc]
        · intro t
          rw [stream_append_fields,List.append_assoc]
          simp [readMany,cf,cg]

theorem Codec.BlockShape.list {α : Type} {c : Codec α} {count : α → ℕ} (hc : c.BlockShape count) :
    c.list.BlockShape (fun as => 1+(as.map count).sum) := by
  intro bits as rest h
  cases hn : natCodec.get bits with
  | none => simp [Codec.list,hn] at h
  | some p =>
    rcases p with ⟨n,mid⟩
    have hread : readMany c n mid = some (as,rest) := by simpa [Codec.list,hn] using h
    obtain ⟨fs,hfs,he,cf⟩ := Codec.blockShape_nat bits n mid hn
    obtain ⟨gs,hgs,hm,cg⟩ := readMany_blockShape hc n mid as rest hread
    refine ⟨fs++gs,by simp only [List.length_append,hfs,hgs],?_,?_⟩
    · rw [he,hm,stream_append_fields,List.append_assoc]
    · intro t
      rw [stream_append_fields,List.append_assoc]
      simp [Codec.list,cf,cg]

theorem rawCodec_blockShape :
    rawCodec.BlockShape (fun r => 1+(1+(1+(1+(r.2.2.2.map (fun a => 1+(1+(a.2.map (fun _ => 1)).sum))).sum)))) :=
  Codec.blockShape_nat.pair
    (Codec.blockShape_binary.pair (Codec.blockShape_binary.pair
      ((Codec.blockShape_nat.pair Codec.blockShape_nat.list).list)))

end AdditiveDichotomyRebuild.ComputationalBitModel
