// The canvas is a transient display surface. Never pass decoded text to React.
export class RevealSurface {
  private generation = 0;
  private canvas?: HTMLCanvasElement;

  cover() {
    ++this.generation;
    if (this.canvas) {
      this.canvas.hidden = true;
      this.canvas.width = this.canvas.height = 0;
      this.canvas = undefined;
    }
  }

  begin() {
    this.cover();
    return this.generation;
  }

  current(ticket: number) { return ticket === this.generation; }

  paint(ticket: number, canvas: HTMLCanvasElement, bytes: Uint8Array, authorized: () => boolean) {
    try {
      if (!this.current(ticket) || !authorized() || !canvas.isConnected) return false;
      const ctx = canvas.getContext("2d");
      if (!ctx) return false;
      const font = "16px monospace";
      const width = Math.max(100, Math.min(480, canvas.parentElement?.clientWidth || 280));
      ctx.font = font;
      const rows: string[] = [];
      let row = "", size = 0;
      for (const char of new TextDecoder().decode(bytes)) {
        const advance = ctx.measureText(char).width;
        if (char === "\n" || size + advance > width - 8) {
          rows.push(row);
          row = "";
          size = 0;
        }
        if (char !== "\n") { row += char; size += advance; }
      }
      rows.push(row);
      if (!this.current(ticket) || !authorized()) return false;
      this.canvas = canvas;
      canvas.width = width;
      canvas.height = rows.length * 22 + 6;
      ctx.font = font;
      ctx.fillStyle = getComputedStyle(canvas).color;
      rows.forEach((line, i) => ctx.fillText(line, 4, 18 + 22 * i));
      canvas.hidden = false;
      return true;
    } catch {
      this.cover();
      return false;
    } finally {
      bytes.fill(0);
    }
  }
}
