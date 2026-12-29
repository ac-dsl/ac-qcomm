# ac-qcomm

**Quantum One-Time Pad (QOTP) and Quantum Teleportation** in the AC DSL: two foundational
exact (`0`-error, unconditional) Constructive Cryptography quantum channel constructions in
[`ac-quantum`](../ac-quantum) using [`ac-lang`](../ac-lang) and [`ac-std`](../ac-std).

- **Quantum One-Time Pad (`ACQComm/QOTP.lean`)**:
  `[ key : KEY (Bool × Bool), qch : QCHAN_EAV ] -[ qotp, 0 ]-> qsec : QCHAN_SEC`
  Constructs a one-shot secure quantum channel from a pre-shared 2-bit uniform key and an
  eavesdropped quantum channel (exact `0` security and availability error, using `ACQuantum.Qubit.twirl`
  and `ACQuantum.Qubit.pauli_unpauli`).
- **Quantum Teleportation (`ACQComm/Teleport.lean`)**:
  `[ epr : EPR_PAIR, chan : AUTH1 (Bool × Bool) ] -[ teleport, 0 ]-> qsec : QCHAN_SEC`
  Constructs a one-shot secure quantum channel from a pre-shared Bell pair `|Φ⁺⟩` and a 2-bit
  authenticated classical channel (exact `0` security and availability error, preserving arbitrary
  entanglement with Eve's reference system).

## Building

```sh
./build.sh
```
