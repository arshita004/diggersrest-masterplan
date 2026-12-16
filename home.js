(() => {
  "use strict";

  if (/^#lot-\d+$/i.test(location.hash)) {
    location.replace(`masterplan.html${location.hash}`);
    return;
  }

  const dialog = document.querySelector("#enquiryDialog");
  const openButton = document.querySelector("#openEnquiry");
  const closeButton = document.querySelector("#closeEnquiry");
  const form = document.querySelector("#interestForm");

  const openDialog = () => {
    if (!dialog) return;
    dialog.showModal();
    document.body.classList.add("dialog-open");
    window.setTimeout(() => form?.querySelector('[name="name"]')?.focus(), 50);
  };

  const closeDialog = () => {
    dialog?.close();
  };

  openButton?.addEventListener("click", openDialog);
  closeButton?.addEventListener("click", closeDialog);

  dialog?.addEventListener("click", (event) => {
    if (event.target === dialog) closeDialog();
  });

  dialog?.addEventListener("close", () => {
    document.body.classList.remove("dialog-open");
    openButton?.focus();
  });

  form?.addEventListener("submit", async (event) => {
    event.preventDefault();
    if (!form.reportValidity()) return;

    const submit = form.querySelector('button[type="submit"]');
    const status = form.querySelector(".form-status");
    const accessKey = String(
      window.DIGGERS_CONFIG?.web3FormsAccessKey || "",
    ).trim();

    status.className = "form-status";
    if (!accessKey) {
      status.textContent =
        "Online enquiries are currently being configured. Please try again soon.";
      status.classList.add("is-error");
      return;
    }

    const payload = new FormData(form);
    const name = String(payload.get("name") || "").trim();
    const message = String(payload.get("customer_message") || "").trim();
    payload.delete("customer_message");
    payload.set("access_key", accessKey);
    payload.set(
      "subject",
      `New Diggers Rest Business Park general enquiry | ${name}`,
    );
    payload.set("from_name", "Diggers Rest Business Park Website");
    payload.set("message", message || "Not provided");
    payload.set("Page", location.href.split("#")[0]);

    const originalLabel = submit.innerHTML;
    submit.disabled = true;
    submit.setAttribute("aria-busy", "true");
    submit.textContent = "Sending…";
    status.textContent = "Sending your enquiry…";

    try {
      const response = await fetch(form.action, {
        method: "POST",
        body: payload,
      });
      const result = await response.json().catch(() => ({}));
      if (!response.ok || !result.success) {
        throw new Error(result.message || `Request failed (${response.status})`);
      }

      form.reset();
      status.textContent =
        "Thank you. Your enquiry has been sent and the project team will be in touch.";
      status.classList.add("is-success");
    } catch (error) {
      console.error("General enquiry failed", error);
      status.textContent =
        "Sorry, your enquiry could not be sent. Please try again shortly.";
      status.classList.add("is-error");
    } finally {
      submit.disabled = false;
      submit.removeAttribute("aria-busy");
      submit.innerHTML = originalLabel;
    }
  });
})();
