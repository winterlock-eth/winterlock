// Byte transport for USB board diagnostics.
export type LinkKind = 'serial'

export interface TransportEvents {
  /** Bytes from the board, as they came: frames, and on a real board the bootloader's text too. */
  data(bytes: Uint8Array): void
  /** The link closed: unplugged or closed by the app. */
  closed(why: string): void
}

export interface Transport {
  readonly kind: LinkKind
  /** A name for the screen: "USB serial (CP2102)". */
  readonly label: string
  open(events: TransportEvents): Promise<void>
  write(bytes: Uint8Array): Promise<void>
  close(): Promise<void>
}
