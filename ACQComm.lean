/-
# ac-qcomm: Quantum Communication Primitives in Constructive Cryptography

Proves exact (`0`-error, unconditional, standard Lean axioms only) Constructive Cryptography
security of two foundational quantum communication protocols in `ACQuantum.QSys`:

1. **Quantum One-Time Pad (`ACQComm.QOTP`)**:
   `[ key : KEY (Bool × Bool), qch : QCHAN_EAV ] -[ qotp, 0 ]-> qsec : QCHAN_SEC`
2. **Quantum Teleportation (`ACQComm.Teleport`)**:
   `[ epr : EPR_PAIR, chan : AUTH1 (Bool × Bool) ] -[ teleport, 0 ]-> qsec : QCHAN_SEC`
-/
import ACQComm.Resources
import ACQComm.QOTP
import ACQComm.Teleport
